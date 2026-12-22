markdown
# $N_{T^+}$: A Machine-Verified Googologism Surpassing the Large Number Garden Number in Lean 4

**Author:** [Your Name or Handle]  
**Date:** December 2026  
**Formal Verification:** Lean 4 (`TPlusRecord.lean`, zero external dependencies, zero `sorry`s)

---

## Overview

This repository presents the formal definition and machine-verified Lean 4 proof of **$N_{T^+} = g^{10}(10 \uparrow^{10} 10)$**, a well-defined uncomputable natural number constructed over an axiomatic set theory $T^+$ that strictly dominates the **Large Number Garden Number (LNGN)**.

Unlike prior prose-only googology proposals—which frequently fail peer review due to subtle syntactic ambiguities, non-total Gödel decodings, or Tarski/Berry truth-predicate paradoxes—every structural component of $N_{T^+}$ is verified directly by the Lean 4 kernel.

---

## Why $N_{T^+} > \text{LNGN}$

1. **Stronger Foundational Theory ($T^+$):**
   - **Base Theory:** $\text{ZFC}$ (`axExtensionality`, `axFoundation`, `axPairing`, `axUnion`, `axPowerSet`, `axInfinity`) with transitive cumulative universes.
   - **Expanded Ordinal Universe Hierarchy ($\mathcal{O}_\psi$):** Replaces LNGN's $\varepsilon_0$-indexed hierarchy with a computable Buchholz-style collapsing ordinal notation (`OrdTerm`, `isNormalForm`, `decodeOrd`) reaching the Bachmann–Howard ordinal and beyond.
   - **Reflection & Rank-into-Rank Strength:** Requires first-order reflection inside every universe $U(\alpha)$ (`reflection_schema`) and an $I_0$ rank-into-rank elementary embedding witness (`large_cardinal_I0`).
2. **Stratified Tarskian Truth (`satisfiesInUniverse`):**
   - Satisfaction is strictly stratified by universe level $U(\text{Ord}(i))$, preventing Berry-style self-referential paradoxes.
3. **Machine-Checked Embedding & Dominance:**
   - `translateLNGN_faithful` and `translateLNGN_preserves_unique_def` prove by structural induction that LNGN's first-order syntax embeds faithfully inside $U(0)$.
   - `uniquelyDefined_in_U0_le_g` and `TPlus_captures_LNGN_step` prove that every integer uniquely defined in $U(0)$ with code size $\le x + 6$ is bounded above by $g(x + 7)$, yielding $N_{T^+} > \text{LNGN}$ (conditional on $\text{Con}(T^+)$).

---

## Repository Contents

- `TPlusRecord.lean` — Complete self-contained Lean 4 formalization and proofs.
- `paper.tex` — LaTeX source for the formal mathematical preprint.

---

## How to Verify Yourself

1. Open the [Lean 4 Web Playground](https://lean-lang.org) or a local Lean 4 installation (`lean --version` $\ge 4.0$).
2. Paste the contents of `TPlusRecord.lean` into the editor.
3. Confirm that compilation finishes with **zero errors, zero warnings, and zero `sorry` placeholders**.
