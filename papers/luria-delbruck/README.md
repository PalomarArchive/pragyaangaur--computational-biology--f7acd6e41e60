# Luria-Delbrück threshold paper

The four-page [manuscript](paper.pdf) contains a self-contained proof of the full threshold conjecture and the finite canonical sequence result. The [source](paper.tex) is standard LaTeX and uses only common packages. The PDF has the title and author metadata embedded.

To rebuild the paper, run `tectonic paper.tex` or compile `paper.tex` with a current TeX distribution. The [formal supplement ZIP](lean-supplement.zip) contains the pinned Lean project, proof sources and replay script. The supplement is documented in [the proof report](../../docs/luria-delbruck.md). The paper is ready for author review before deposit. No submission has been made.

For an eventual Zenodo record, the PDF, LaTeX source and formal supplement should be uploaded together and the record type can be preprint. The mathematical subject is population genetics and applied probability. An arXiv submission with an accessible Lean project link would also be eligible for Paperlane's normal mathematics feed and Lean build check if it were listed in the mathematics feed. The current private repository cannot be built through Paperlane's anonymous clone workflow.

Paperlane extracts repository links from the arXiv abstract and comments fields, so an eventual arXiv record should include a comment such as `Lean 4 formalization: https://github.com/pragyaangaur/mathematical-biology` after the intended code is available for public cloning. The Zenodo deposit alone does not enter that feed.
