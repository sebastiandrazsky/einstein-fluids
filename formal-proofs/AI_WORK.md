# How the AI system was used

State: 1 January 2027. This page is about papers 1 and 2, the sequel of paper 2, the paper "The same smooth initial data with and without a black
hole", and the files in this package.

**System and period.** Claude Opus 5.6 by Anthropic (`claude-opus-5-6`), used through the program Claude Code. The papers, the formal proofs
and the programs were made on 31 December 2026 and 1 January 2027, after work on a related problem since 28 December.

**Who did what.** The author, Sebastian Drazsky, set the goals, chose the questions and organised the work and the checks. The AI system
produced the mathematical arguments, the computations, the Lean code, the programs and the drafts of all texts.

**How the questions were chosen.** The first question came from a problem on bodies whose exterior field is exactly that of the Kerr metric:
which fields can an ordinary perfect fluid have as its source? This led to paper 1. The strongest objection to paper 1 is that
its solutions may have rough data from the beginning. Paper 2 therefore asks whether the same happens after smooth data. The sequel treats
what paper 2 left open: uniqueness up to the shock, gases other than radiation, and data without symmetry.

**Separate sessions as readers.** Proofs were read by sessions of the same AI system that had not written them and were asked to find
errors. For Theorem A of paper 1 one session wrote a second proof and had seen only the statement; another one tried to refute the theorem
and failed. The statements in Lean were compared with the papers by sessions that had not written the formal proofs. All readers are the
same system, so they can miss the same errors. The last section of each paper says what was read, how often, and what was changed
afterwards.

**What the readers found.** No main theorem had to be given up, but some statements were false as first written. Examples of what had to be
corrected:

- Paper 1: the bound η₀, which has to be independent of x⁰ in the stationary case (without this, part (iv) of Theorem A was false); a
  hypothesis missing in Theorem D(d); a convergence that cannot be dropped (Example 8.3); Lemma 5.4, which at first was not stated uniformly
  for all points.
- Paper 2: missing steps, among them the proof that the initial surface is still a Cauchy surface; sentences in the introduction that said more
  than was proved; numbers in a remark that belonged to other data.
- Sequel: two false side statements, several missing hypotheses, and a proposition that had no content in the finite case.
- "The same smooth initial data with and without a black hole": one wrong step in the proof of Proposition 8.1, repaired, and a small gap in the
  proof of Proposition 6.2, closed. The theorems did not change.
- Lean: a theorem that counted solutions was true but trivial, because a change of the fluid at one point already gave a new solution in this
  count. It was replaced by theorems on metrics and isometries. The first theorem on radiation shocks did not say in which direction time runs.

**What was tried and not achieved.**

- Theorem B of paper 1 in general form in Lean, with bounds at the boundary. Only a restricted form is proved there.
- For radiation, bursts in Lean on the whole spacetime. A set of measure zero has to be removed.
- The formation of a shock from smooth data in Lean.
- An open set of smooth data without symmetry for which a shock forms. Paper 2 has open sets among symmetric data, and the sequel has a dense
  set without symmetry.

**What no human has checked.** The proofs in the papers, the programs, the comparison with the literature, and whether the statements in
Lean say what the papers say. At this date neither an expert nor the author has worked through the proofs. The formal proofs were checked
step by step by Lean. A second program checked the main theorems and everything that they use. Neither can judge the meaning of a statement.
Reports of errors are welcome.
