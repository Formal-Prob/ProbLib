#!/bin/sh
# Makes the website of the library in `site/`: a map of all results, drawn by LeanBrowse.
# Usage: scripts/website.sh path/to/LeanBrowse
# It shows the last commit, not uncommitted changes. Open `site/index.html` to check it.
#
# For maintainers: GitHub Pages serves the branch `gh-pages`, which has one commit, so that old copies do not
# make the repository larger. To publish the new website, replace that branch, and no other:
#   cd site && git init -b gh-pages && git add -A && git commit -m "Website"
#   git push --force https://github.com/Formal-Prob/ProbLib.git gh-pages
set -eu
leanbrowse=$(cd "$1" && pwd)
cd "$(dirname "$0")/.."
lake build :blueprint
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/ProbLib"
git archive HEAD | tar -xf - -C "$tmp/ProbLib"
# Of the build, the map needs only the compiled blueprint, the traces that show it is up to date, and the
# `.ilean` files, which tell it which names come from Mathlib.
git ls-files '*.lean' | sed 's/\.lean$//' | while read -r m; do
  ls -d ".lake/build/lib/lean/$m.trace" ".lake/build/lib/lean/$m.ilean" \
    ".lake/build/blueprint/module/$m.tex.trace" ".lake/build/blueprint/module/$m.artifacts" 2>/dev/null || true
done | tar -cf - -T - | tar -xf - -C "$tmp/ProbLib"
rm -rf site
python3 "$leanbrowse/tools/website.py" site "$tmp/ProbLib"
touch site/.nojekyll  # GitHub Pages then serves the files as they are
