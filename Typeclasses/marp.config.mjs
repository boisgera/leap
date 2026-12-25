// Marp CLI configuration: replace Marp's default highlight.js highlighter
// (which has no Lean 4 grammar) with Shiki, which ships one.
import { readFileSync } from 'node:fs'
import { bundledLanguages, bundledThemes, createHighlighter } from 'shiki'

// Shiki's Lean 4 grammar delegates the body of `--` and doc comments to an
// embedded `source.lean4.markdown` grammar that Shiki does not ship. With that
// grammar missing, line comments are not recognized at all (they render as
// plain text). Drop the dangling includes so comments get their own scope.
const dropMissingIncludes = (node) => {
  if (Array.isArray(node)) {
    return node
      .filter((x) => !(x && x.include === 'source.lean4.markdown'))
      .map(dropMissingIncludes)
  }
  if (node && typeof node === 'object') {
    return Object.fromEntries(
      Object.entries(node).map(([k, v]) => [k, dropMissingIncludes(v)]),
    )
  }
  return node
}
const lean4 = (await bundledLanguages.lean4()).default.map(dropMissingIncludes)

// GitHub Light, with comments in a darker grey than its default #6A737D.
const baseTheme = (await bundledThemes['github-light']()).default
const theme = {
  ...baseTheme,
  name: 'github-light-lean',
  tokenColors: [
    ...baseTheme.tokenColors,
    {
      scope: ['comment', 'punctuation.definition.comment'],
      settings: { foreground: '#5F6B7A' },
    },
  ],
}

// Shiki highlighters are created asynchronously, but Marp's highlighter
// callback is synchronous: load the grammars once, up front.
const shiki = await createHighlighter({
  themes: [theme],
  langs: [...lean4, 'python', 'shell', 'json'],
})

const escapeHtml = (s) =>
  s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;')

// Replace `<!-- frontmatter: some-file.yaml -->` with the Marp directives stored
// in that file (path relative to this config), so that decks can share them.
// The file is read at each render, but `--watch` does not track it: after editing
// it, reload the page (or save the deck again) to see the change.
const includeFrontmatter = (markdown) =>
  markdown.replace(
    /^<!--\s*frontmatter:\s*(\S+)\s*-->[ \t]*$/m,
    (_, file) =>
      `<!--\n${readFileSync(new URL(file, import.meta.url), 'utf8').trimEnd()}\n-->`,
  )

export default {
  engine: ({ marp }) => {
    // Treat single newlines in paragraphs as spaces (standard Markdown),
    // instead of Marp's default of turning them into line breaks.
    marp.markdown.set({ breaks: false })
    marp.highlighter = (code, lang) => {
      const language = lang === 'lean' ? 'lean4' : lang
      if (!shiki.getLoadedLanguages().includes(language)) return escapeHtml(code)
      // Shiki returns a full <pre class="shiki"><code>…</code></pre> block;
      // keep only the inner token spans so Marp's own <pre> wrapper (and its
      // theme styling / auto-scaling) stays in charge.
      const html = shiki.codeToHtml(code, { lang: language, theme: theme.name })
      return html.replace(/^<pre[^>]*><code[^>]*>/, '').replace(/<\/code><\/pre>\s*$/, '')
    }
    const render = marp.render.bind(marp)
    marp.render = (markdown, ...args) =>
      render(includeFrontmatter(markdown), ...args)
    return marp
  },
}
