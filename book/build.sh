#!/bin/bash
# build.sh — Build the Mathematical Physics in Lean 4 book
# Pre-processes Unicode in leancode blocks to avoid slow listings literate processing
set -e

TEXFILE="${1:-main.tex}"
BASENAME="${TEXFILE%.tex}"
BUILDDIR=".build"

echo "=== Building $TEXFILE ==="

# Create build directory with copies
rm -rf "$BUILDDIR"
mkdir -p "$BUILDDIR/chapters" "$BUILDDIR/appendices" "$BUILDDIR/frontmatter" \
         "$BUILDDIR/backmatter" "$BUILDDIR/figures"

# Copy infrastructure files
cp -f preamble.tex leanstyle.tex notation.tex "$TEXFILE" "$BUILDDIR/"
cp -f backmatter/*.bib "$BUILDDIR/backmatter/" 2>/dev/null || true
cp -f figures/*.tex "$BUILDDIR/figures/" 2>/dev/null || true

# Copy chapter/appendix/frontmatter files
cp -f chapters/*.tex "$BUILDDIR/chapters/"
cp -f appendices/*.tex "$BUILDDIR/appendices/"
cp -f frontmatter/*.tex "$BUILDDIR/frontmatter/"

echo "=== Pre-processing Unicode in leancode blocks ==="
python3 << 'PYEOF'
import os, re, glob

# Unicode -> escaped LaTeX replacement for use with listings escapeinside
# Format: (*\ensuremath{...}*) where (* and *) are the escape delimiters
REPLACEMENTS = {
    '\u03b1': r'(*\ensuremath{\alpha}*)',
    '\u03b2': r'(*\ensuremath{\beta}*)',
    '\u03b3': r'(*\ensuremath{\gamma}*)',
    '\u03b4': r'(*\ensuremath{\delta}*)',
    '\u03b5': r'(*\ensuremath{\varepsilon}*)',
    '\u03b7': r'(*\ensuremath{\eta}*)',
    '\u03b8': r'(*\ensuremath{\theta}*)',
    '\u03bb': r'(*\ensuremath{\lambda}*)',
    '\u03bc': r'(*\ensuremath{\mu}*)',
    '\u03bd': r'(*\ensuremath{\nu}*)',
    '\u03c0': r'(*\ensuremath{\pi}*)',
    '\u03c1': r'(*\ensuremath{\rho}*)',
    '\u03c3': r'(*\ensuremath{\sigma}*)',
    '\u03c4': r'(*\ensuremath{\tau}*)',
    '\u03c6': r'(*\ensuremath{\varphi}*)',
    '\u03c8': r'(*\ensuremath{\psi}*)',
    '\u03c9': r'(*\ensuremath{\omega}*)',
    '\u03b9': r'(*\ensuremath{\iota}*)',
    '\u0393': r'(*\ensuremath{\Gamma}*)',
    '\u0394': r'(*\ensuremath{\Delta}*)',
    '\u039b': r'(*\ensuremath{\Lambda}*)',
    '\u03a3': r'(*\ensuremath{\Sigma}*)',
    '\u03a9': r'(*\ensuremath{\Omega}*)',
    '\u2192': r'(*\ensuremath{\rightarrow}*)',
    '\u2190': r'(*\ensuremath{\leftarrow}*)',
    '\u2194': r'(*\ensuremath{\leftrightarrow}*)',
    '\u27e8': r'(*\ensuremath{\langle}*)',
    '\u27e9': r'(*\ensuremath{\rangle}*)',
    '\u2200': r'(*\ensuremath{\forall}*)',
    '\u2203': r'(*\ensuremath{\exists}*)',
    '\u00ac': r'(*\ensuremath{\lnot}*)',
    '\u2227': r'(*\ensuremath{\land}*)',
    '\u2228': r'(*\ensuremath{\lor}*)',
    '\u22a2': r'(*\ensuremath{\vdash}*)',
    '\u2264': r'(*\ensuremath{\leq}*)',
    '\u2265': r'(*\ensuremath{\geq}*)',
    '\u2260': r'(*\ensuremath{\neq}*)',
    '\u2248': r'(*\ensuremath{\approx}*)',
    '\u2208': r'(*\ensuremath{\in}*)',
    '\u2209': r'(*\ensuremath{\notin}*)',
    '\u2282': r'(*\ensuremath{\subset}*)',
    '\u2286': r'(*\ensuremath{\subseteq}*)',
    '\u2283': r'(*\ensuremath{\supset}*)',
    '\u2287': r'(*\ensuremath{\supseteq}*)',
    '\u2229': r'(*\ensuremath{\cap}*)',
    '\u222a': r'(*\ensuremath{\cup}*)',
    '\u2205': r'(*\ensuremath{\emptyset}*)',
    '\u2115': r'(*\ensuremath{\mathbb{N}}*)',
    '\u2124': r'(*\ensuremath{\mathbb{Z}}*)',
    '\u211a': r'(*\ensuremath{\mathbb{Q}}*)',
    '\u211d': r'(*\ensuremath{\mathbb{R}}*)',
    '\u2102': r'(*\ensuremath{\mathbb{C}}*)',
    '\u2b1d': r'(*\ensuremath{\cdot}*)',
    '\u2218': r'(*\ensuremath{\circ}*)',
    '\u00d7': r'(*\ensuremath{\times}*)',
    '\u2295': r'(*\ensuremath{\oplus}*)',
    '\u2297': r'(*\ensuremath{\otimes}*)',
    '\u2207': r'(*\ensuremath{\nabla}*)',
    '\u2202': r'(*\ensuremath{\partial}*)',
    '\u222b': r'(*\ensuremath{\int}*)',
    '\u2211': r'(*\ensuremath{\sum}*)',
    '\u220f': r'(*\ensuremath{\prod}*)',
    '\u27f9': r'(*\ensuremath{\Longrightarrow}*)',
    '\u25b8': r'(*\ensuremath{\blacktriangleright}*)',
    '\u2080': r'(*\ensuremath{_0}*)',
    '\u2081': r'(*\ensuremath{_1}*)',
    '\u2082': r'(*\ensuremath{_2}*)',
    '\u2083': r'(*\ensuremath{_3}*)',
    '\u00b2': r'(*\ensuremath{^2}*)',
    '\u00b7': r'(*\ensuremath{\cdot}*)',
    '\U0001d524': r'(*\ensuremath{\mathfrak{g}}*)',
    '\U0001d525': r'(*\ensuremath{\mathfrak{h}}*)',
}

# Simpler replacements for \ilean{} (no escapeinside needed, uses $...$)
ILEAN_REPLACEMENTS = {
    '\u03b1': r'$\alpha$',
    '\u03b2': r'$\beta$',
    '\u03b3': r'$\gamma$',
    '\u03b4': r'$\delta$',
    '\u03b5': r'$\varepsilon$',
    '\u03b7': r'$\eta$',
    '\u03bb': r'$\lambda$',
    '\u03c9': r'$\omega$',
    '\u03a9': r'$\Omega$',
    '\u2192': r'$\rightarrow$',
    '\u2190': r'$\leftarrow$',
    '\u2200': r'$\forall$',
    '\u2203': r'$\exists$',
    '\u00ac': r'$\lnot$',
    '\u2227': r'$\land$',
    '\u2228': r'$\lor$',
    '\u2080': r'$_0$',
    '\u2081': r'$_1$',
    '\u2082': r'$_2$',
    '\u2083': r'$_3$',
    '\U0001d524': r'$\mathfrak{g}$',
    '\U0001d525': r'$\mathfrak{h}$',
}

def process_file(filepath):
    with open(filepath, 'r', encoding='utf-8') as f:
        content = f.read()
    has_leancode = r'\begin{leancode}' in content
    has_ilean_unicode = bool(re.search(r'\\ilean\{[^}]*[^\x00-\x7f]', content))
    if not has_leancode and not has_ilean_unicode:
        return False
    changed = False
    # Process leancode blocks
    if has_leancode:
        parts = re.split(r'(\\begin\{leancode\}.*?\\end\{leancode\})', content, flags=re.DOTALL)
        new_parts = []
        for part in parts:
            if part.startswith(r'\begin{leancode}'):
                new_part = part
                for uni, latex in REPLACEMENTS.items():
                    if uni in new_part:
                        new_part = new_part.replace(uni, latex)
                        changed = True
                new_parts.append(new_part)
            else:
                new_parts.append(part)
        content = ''.join(new_parts)
    # Process \ilean{} with Unicode: replace with \texttt{} containing LaTeX math
    if has_ilean_unicode:
        def replace_ilean(m):
            inner = m.group(1)
            for uni, latex in ILEAN_REPLACEMENTS.items():
                inner = inner.replace(uni, latex)
            return r'\texttt{' + inner + '}'
        new_content = re.sub(r'\\ilean\{([^}]*[^\x00-\x7f][^}]*)\}', replace_ilean, content)
        if new_content != content:
            content = new_content
            changed = True
    if changed:
        with open(filepath, 'w', encoding='utf-8') as f:
            f.write(content)
    return changed

count = 0
for pattern in ['.build/chapters/*.tex', '.build/appendices/*.tex', '.build/frontmatter/*.tex']:
    for filepath in sorted(glob.glob(pattern)):
        if process_file(filepath):
            count += 1
            print(f'  Processed: {filepath}')
print(f'Pre-processed {count} files')
PYEOF

# Compile in build directory
cd "$BUILDDIR"

echo "=== Running pdflatex (pass 1) ==="
/Library/TeX/texbin/pdflatex -interaction=nonstopmode "$TEXFILE" 2>&1 | \
  grep -E "^(Chapter|Part |Output |!|.*Error)" || true

echo "=== Running bibtex ==="
/Library/TeX/texbin/bibtex "$BASENAME" 2>&1 | grep -v "^$" || true

echo "=== Running pdflatex (pass 2) ==="
/Library/TeX/texbin/pdflatex -interaction=nonstopmode "$TEXFILE" 2>&1 | \
  grep -E "^(Chapter|Part |Output |!|.*Error)" || true

echo "=== Running pdflatex (pass 3) ==="
/Library/TeX/texbin/pdflatex -interaction=nonstopmode "$TEXFILE" 2>&1 | \
  grep -E "^(Chapter|Part |Output |!|.*Error)" || true

# Copy result back
cd ..
cp -f "$BUILDDIR/${BASENAME}.pdf" . 2>/dev/null && \
  echo "=== PDF: ${BASENAME}.pdf ===" && ls -lh "${BASENAME}.pdf"

echo "=== Done ==="
