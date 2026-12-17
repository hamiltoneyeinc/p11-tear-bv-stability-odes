// House template for the FormalGen Optics preprints: one plain column, no boxes, no tints.
//
// Conventions for every paper that imports this file:
//   - Bind each reported result with R(data, "key"). A missing key aborts compilation.
//   - Put the full scope statement and the full disclosures in end-of-paper sections.
//     The template has no parameter for them, so an old call with a note argument fails loudly.
//   - Give every figure and table a caption, a label, and a reference in the text. Let figures
//     flow in place and leave their placement argument unset.
//   - Draw plots 6.80 in wide: 8.5 in of paper minus two 0.85 in margins.
//   - Write \; after #R(...) or #raw(...), because Typst consumes a bare semicolon there.

#let R(data, key) = {
  if key not in data {
    panic("Missing receipt key in paper: " + key)
  }
  str(data.at(key))
}

#let accent = rgb("#0071BC")
#let doi_link(doi) = link("https://doi.org/" + doi, doi)

// Booktabs rules. Use them inside table(...) and add no other strokes.
#let toprule = table.hline(stroke: 0.9pt)
#let midrule = table.hline(stroke: 0.45pt)
#let bottomrule = table.hline(stroke: 0.9pt)

#let opto_paper(
  title: "",
  running_title: "",
  subtitle: none,
  authors: (),
  affiliations: (),
  orcid: none,
  email: none,
  date: "",
  doi: none,
  concept_doi: none,
  abstract: [],
  keywords: (),
  body,
) = {
  let running = if running_title != "" { running_title } else { title }

  set document(title: title, author: authors, keywords: keywords)
  set page(
    paper: "us-letter",
    margin: 0.85in,
    numbering: "1",
    number-align: center,
    header: context {
      if counter(page).get().first() > 1 {
        set text(size: 8.5pt, style: "italic", fill: luma(90))
        grid(
          columns: (1fr, auto),
          column-gutter: 1em,
          align: (left, right),
          running,
          [Preprint (not yet peer reviewed) · C. Hamilton, O.D.],
        )
      }
    },
  )

  set text(font: "New Computer Modern", size: 10pt, lang: "en")
  set par(justify: true, leading: 0.55em, spacing: 0.85em)

  set heading(numbering: "1.1")
  show heading.where(level: 1): set text(size: 12pt)
  show heading.where(level: 1): set block(above: 1.3em, below: 0.6em)
  show heading.where(level: 2): set text(size: 10.5pt)
  show heading.where(level: 2): set block(above: 1.1em, below: 0.55em)

  show link: set text(fill: accent)
  show ref: set text(fill: accent)
  show cite: set text(fill: accent)

  set figure(gap: 0.65em)
  show figure: set block(above: 1.3em, below: 1.3em)
  show figure.caption: it => block(width: 100%, {
    set align(left)
    set text(size: 8.6pt)
    set par(justify: false, leading: 0.48em)
    it
  })

  set table(stroke: none, inset: (x: 5pt, y: 3.6pt))
  show table: set text(size: 8.8pt)
  show table: set par(justify: false, leading: 0.5em)

  show bibliography: set text(size: 9pt)
  show bibliography: set par(leading: 0.48em, spacing: 0.7em)

  // Title block
  align(center, {
    set par(justify: false)
    set text(hyphenate: false)
    block(below: 0.75em, text(size: 15.5pt, weight: "bold", title))
    if subtitle != none {
      block(below: 1.1em, text(size: 11pt, style: "italic", subtitle))
    }
    block(below: 0.6em, text(size: 11pt, weight: "bold", authors.join(", ")))

    set text(size: 9pt)
    if affiliations.len() > 0 {
      block(below: 0.6em, affiliations.join(" · "))
    }
    let contact = ()
    if orcid != none { contact.push([ORCID #link("https://orcid.org/" + orcid, orcid)]) }
    if email != none { contact.push(link("mailto:" + email, email)) }
    if contact.len() > 0 {
      block(below: 0.6em, contact.join([ · ]))
    }
    block(below: 0.6em, [#date · Preprint (not yet peer reviewed)])
    let identifiers = ()
    if doi != none { identifiers.push([DOI #doi_link(doi)]) }
    if concept_doi != none { identifiers.push([Concept DOI #doi_link(concept_doi)]) }
    if identifiers.len() > 0 {
      block(below: 0.6em, identifiers.join([ · ]))
    }
  })

  // Abstract
  v(0.5em)
  align(center, text(size: 10.5pt, weight: "bold")[Abstract])
  pad(x: 0.25in)[
    #abstract
    #if keywords.len() > 0 [
      #parbreak()
      #text(size: 9pt)[*Keywords:* #keywords.join("; ")]
    ]
  ]

  body
}
