# Use of AI tools

This work was produced with substantial assistance from AI systems: Anthropic's Claude models, run as several cooperating agents under the author's direction.

**What the AI systems did.**
- Found the problem: they surveyed recent results and matched them against open questions.
- Produced the mathematical arguments, including the proof of Theorem 1 and its application to the Amir–Shapira–Tyomkyn question.
- Wrote the drafts of the manuscript.
- Ran the literature and novelty search.
- Wrote the whole Lean 4 formalization.
- Did the verification work:
  - two independent formalizations of the original question;
  - the dependency-closure audit;
  - the re-check with an independent kernel;
  - the clean-environment rebuild.

**How it was checked.**
- **Several independent AI referees** checked the proofs before formalization, using exact and brute-force computation for parameter and small-case checks.
- **The formalization:** every result listed in `lean/README.md` is machine-checked by the Lean 4 kernel, and independently by the nanoda type checker (see `verification/`). The only axioms used are the three standard ones: `propext`, `Classical.choice` and `Quot.sound`.
- **Later results:** part (D-v2) of Theorem D, Corollary D′, Remark 7.2 and Proposition 7.3 were obtained after the other results and checked in the same way: a further blind AI referee pass, an independent AI referee reading of the revised text, AI-written scripts for the numerical comparison of the two parts of Theorem D (`computations/`), and, for (D-v2) and Corollary D′, the Lean formalization with the same audit and nanoda re-check. Proposition 7.3 and the variant constant in Remark 7.2 are **not formalized**; they rest on the AI referee checks and the proofs in the paper only.
- **Statement correspondence:** this is the part a machine check cannot certify. Two independent formalizations of the question were each written, by a separate AI agent, from the Amir–Shapira–Tyomkyn paper alone, without access to this project's formal statements, and are proved equivalent to the statement proved here (see `lean/P1Lean/AST_AUDIT.md`). For part (D-v2), a second statement written in Mathlib-only terms is proved equivalent to the project's specification (see `lean/P1Lean/STATEMENTS.md`).

**Limits.**
- As of the preprint date, **no human expert has reviewed the mathematics.**
- A machine-checked proof certifies correctness relative to its formal statement, not novelty or significance.
- The literature search was AI-assisted and may be incomplete; see `docs/NOVELTY.md`.

**Human role.** The author, Michael Amor Righi, acted as research director and technical orchestrator. He did not derive the proofs by hand; he designed and directed the process through which they were found, challenged, refined and formally verified. His contributions:

- **Research strategy:** a methodology that uses recent mathematical breakthroughs to identify opportunities on other open problems.
- **Problem selection:** evaluating candidate problems and prioritising research directions.
- **Agent orchestration:** coordinating independent AI agents for mathematical discovery, proof construction, literature review, adversarial review and formal verification.
- **Resource allocation:** providing the computing infrastructure, funding AI inference, and deciding which directions warranted further investment.
- **Quality control:** setting the verification requirements, including independent formalizations, dependency audits, independent kernel verification and reproducible builds.
- **Critical decision-making:** evaluating findings, seeking second opinions, challenging conclusions and commissioning further investigations.
- **Publication oversight:** preparation for academic scrutiny.

**Responsibility.** The author takes full responsibility for the entire content of this work, including the correctness of its proofs, irrespective of how they were produced, as well as for its transparency, attribution and reproducibility.

In short, the AI agents carried out the mathematical research, and the author engineered and directed the research process.
