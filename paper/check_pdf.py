#!/usr/bin/env python3
"""Optional offline checks of PDF navigation and citations. Requires pypdf."""

from pathlib import Path
import re
import subprocess
import sys

from pypdf import PdfReader

ROOT = Path(__file__).resolve().parents[1]


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def main():
    subprocess.run([sys.executable, "-B", "paper/links.py"], cwd=ROOT, check=True)
    definitions = (ROOT / ".work/paper/destinations.tex").read_text(encoding="utf-8")
    numbers = set(re.findall(r"\\endcsname\{([0-9]+)\}", definitions))
    library = {url.replace(r"\#", "#") for url in
               re.findall(r"\\endcsname\{(https://[^}]+)\}", definitions)}
    require(numbers and library, "Missing Lean destination list")
    refs = (ROOT / "paper/references.tex").read_text(encoding="utf-8")
    cites = {"cite." + k for k in re.findall(r"\\bibitem\{([^{}]+)\}", refs)}
    pdf = PdfReader(ROOT / "paper.pdf", strict=True)
    destinations = pdf.named_destinations
    targets = {name: pdf.get_destination_page_number(dest)
               for name, dest in destinations.items()}
    require(all(n is not None and 0 <= n < len(pdf.pages) for n in targets.values()),
            "A named destination has no page")
    outgoing, external = [], []
    for n, page in enumerate(pdf.pages):
        for ref in page["/Annots"] if "/Annots" in page else ():
            annotation = ref.get_object()
            require(annotation.get("/Subtype") == "/Link", f"Unexpected annotation on page {n+1}")
            action = annotation["/A"]
            if action["/S"] == "/GoTo":
                dest = str(action["/D"])
                require(dest in targets, f"Unresolved target {dest} on page {n+1}")
                outgoing.append((n, dest))
            else:
                require(action["/S"] == "/URI", f"Unexpected action on page {n+1}")
                url = str(action["/URI"])
                require(url.startswith("https://") and not re.search(r"[\s\\]", url),
                        f"Malformed or local URI on page {n+1} {url}")
                external.append(url)
    require(library == {u for u in external if "/TensorWightman/blob/" in u},
            "PDF library links differ from the pinned source map")
    require(cites == {val for _, val in outgoing if val.startswith("cite.")},
            "PDF references do not agree with the bibliography")
    for prefix in ["source-", "article-"]:
        actual = {d.removeprefix(prefix) for d in targets if d.startswith(prefix)}
        require(numbers == actual, f"PDF has stale {prefix} destinations")
    for key in numbers:
        a, b = "article-" + key, "source-" + key
        require((targets[a], b) in outgoing and (targets[b], a) in outgoing,
                f"Missing reciprocal link for Lean declaration {key}")
    print(f"{len(pdf.pages)} pages, {len(outgoing)} internal links, "
          f"{len(set(external))} distinct HTTPS links")
    print(f"{len(numbers)} bidirectional proof references, {len(library)} library declarations, "
          f"{len(cites)} cited works or groups of works")


if __name__ == "__main__":
    main()
