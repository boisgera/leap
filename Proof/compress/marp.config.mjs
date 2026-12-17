// Marp CLI configuration: replace Marp's default highlight.js highlighter
// (which has no Lean 4 grammar) with Shiki, which ships one.
import { createHighlighter } from 'shiki'

const theme = 'github-light'

// Shiki highlighters are created asynchronously, but Marp's highlighter
// callback is synchronous: load the grammars once, up front.
const shiki = await createHighlighter({
  themes: [theme],
  langs: ['lean4', 'python', 'shell', 'json'],
})

const escapeHtml = (s) =>
  s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;')

export default {
  engine: ({ marp }) => {
    marp.highlighter = (code, lang) => {
      const language = lang === 'lean' ? 'lean4' : lang
      if (!shiki.getLoadedLanguages().includes(language)) return escapeHtml(code)
      // Shiki returns a full <pre class="shiki"><code>…</code></pre> block;
      // keep only the inner token spans so Marp's own <pre> wrapper (and its
      // theme styling / auto-scaling) stays in charge.
      const html = shiki.codeToHtml(code, { lang: language, theme })
      return html.replace(/^<pre[^>]*><code[^>]*>/, '').replace(/<\/code><\/pre>\s*$/, '')
    }
    return marp
  },
}
