# Research page

GitHub Pages serves the [preprint page](https://gxh2932.github.io/sharp-circular-law/).
The workflow in `.github/workflows/pages.yml` copies the listed static files,
the BibTeX file and the published manuscript to the same directory. The PDF
is available at `paper.pdf` without a viewer or sign-in.

Keep the Google Search Console verification tag in the HTML head so Google
can recheck ownership of this URL prefix. The sitemap lists the page and PDF.

For a revision, check the title, author, dates, version, DOI, abstract and links
in the HTML, structured data, citation files and both sitemap formats. Keep the
PDF at the URL in `citation_pdf_url`. The repository's v1.0 release is frozen.
Update the SHA256SUMS entries for any tracked manuscript or README edits on main.

The figure shows the eigenvalues of one draw scaled by the variance normalization
after removing the deterministic row-sum eigenvalue. Rebuild it with
`python3 docs/spectrum.py` using NumPy 2.3.5. Differences between numerical
libraries may affect the last digits. This example illustrates a finite matrix.
The proofs do not depend on simulation.
