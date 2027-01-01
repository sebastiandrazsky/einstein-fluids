# How the AI system was used

State: 1 January 2027. This page is about the eleven papers in this repository and the files in this package. Paper 3 is called the sequel, because it
continues paper 2. Paper 4 is "The same smooth initial data with and without a black hole".

**System and period.** Claude Opus 5.6 by Anthropic (`claude-opus-5-6`), used through the program Claude Code. The papers, the formal proofs
and the programs were made on 31 December 2026 and 1 January 2027, after work on a related problem since 28 December.

**Who did what.** The author, Sebastian Drazsky, set the goals, chose the questions and organised the work and the checks. The AI system
produced the mathematical arguments, the computations, the Lean code, the programs and the drafts of all texts.

**How the questions were chosen.** The first question came from a problem on bodies whose exterior field is exactly that of the Kerr metric:
which fields can an ordinary perfect fluid have as its source? This led to paper 1. The strongest objection to paper 1 is that
its solutions may have rough data from the beginning. Paper 2 therefore asks whether the same happens after smooth data. The sequel treats
what paper 2 left open: uniqueness up to the shock, gases other than radiation, and data without symmetry. The later papers take up what the
earlier ones left open, or objections to them: whether there is an open set of data without symmetry (paper 5); whether paper 4 is only an effect of
missing pressure (paper 6); whether the future of dust is unique before the contact (paper 7); which property of a finer theory could select a
future after a shock (paper 8); whether all this survives when there are gravitational waves (paper 9); and how fast a small difference grows
when the fluid has a small viscosity (paper 10, without gravity). Paper 11 uses paper 1 for a question about black holes: can
infalling dust bring one to the extremal state?

**Separate sessions as readers.** Proofs were read by sessions of the same AI system that had not written them and were asked to find
errors. For Theorem A of paper 1 one session wrote a second proof and had seen only the statement; another one tried to refute the theorem
and failed. The statements in Lean were compared with the papers by sessions that had not written the formal proofs. All readers are the
same system, so they can miss the same errors. The last section of each paper says what was read, how often, and what was changed
afterwards.

Papers 5 to 10 were made in the same order of steps. Earlier texts were read by sessions that had not written them. One more session wrote the paper
and went through all proofs again. A further session read the whole paper, derived the main steps again and compared what is quoted from the other
papers with them (paper 10 uses nothing from them). Another one repaired what this reader had found, and one more read the repaired passages. Where this last reader changed something,
only that session has read the change. After the repair none of these papers was read again as a whole, except paper 10, whose last reader read
the whole text but did not derive all proofs again.

Paper 11 was made in the same order of steps. Its data files were found by numerical optimisation. The sixteen inequalities that they have to satisfy were
proved by two programs with interval arithmetic that two sessions wrote separately. An earlier text was read by two sessions, the paper by a further one,
and the repaired passages by one more. After that a proposition on the Cauchy surface and the angular momentum was added (Proposition 9.3). One session wrote it, and
two others derived it again. The last of them also read what had been new in the last corrections. Section 12 of the paper names the passages that only their writer has read.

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
- Paper 5: in an earlier text the theorem on stability was false as worded, because the velocity of a body was followed where there is no matter. Twice
  the order of choices in a proof was circular. All of this was repaired.
- Paper 6: three wrong sentences outside the proofs, a missing hypothesis in Section 10, and two short gaps. In the repair a bound in the proof of
  Lemma 9.2 was false; the last reader found and corrected it.
- Paper 7: no false step in a proof. One claim of priority went too far, one sentence on gases was wrong, and some limits were not stated, above all
  that the solutions end where the density becomes infinite.
- Paper 8: in an earlier text a hypothesis of the theorem on symmetry excluded the very solutions to which it was applied. Three statements in the
  abstract and the introduction said more than was proved; for one of them the proof was extended, the others were corrected. The last reader closed
  several small gaps.
- Paper 9: one sentence of the abstract said more than is proved, closely related work was not cited, and in the proof of Theorem 3.1 an argument on the
  existence of derivatives was missing. The last reader added two reasons that were still missing there.
- Paper 10: the summary of an earlier text did not name the norms, and two of its statements were false without them. Earlier work on test functions
  was not mentioned, one sentence on the energy of the solutions was false, and the numbers of one test could not be reproduced. They were computed
  again, and the last reader confirmed them with a program of its own.
- Paper 11: a gap in the proof that the first horizon lies inside the black hole region (Proposition 8.4), closed in another way than the reader had proposed; a
  false reason in the proof of Lemma 4.4; and wrong statements on earlier work. Older counterexamples with charged shells were not mentioned, and a
  suggestion by East was described wrongly. The abstract did not say that the velocity of the dust is only continuous. The theorems did not change.
- Lean: a theorem that counted solutions was true but trivial, because a change of the fluid at one point already gave a new solution in this
  count. It was replaced by theorems on metrics and isometries. The first theorem on radiation shocks did not say in which direction time runs.

**What was tried and not achieved.**

- Theorem B of paper 1 in general form in Lean, with bounds at the boundary. Only a restricted form is proved there.
- For radiation, bursts in Lean on the whole spacetime. A set of measure zero has to be removed.
- The formation of a shock from smooth data in Lean.
- An open set of smooth data without symmetry for which a shock forms. Papers 2 and 9 have sets that are open in classes of symmetric data, and the
  sequel and paper 9 have dense sets without symmetry. Paper 5 has an open set without symmetry, but there the singularity is a contact of two bodies of dust.
- For radiation, one set of data with and without a black hole. The method of paper 6 gives no body of radiation at rest outside r = 3m.
- A condition that selects the ordinary shock with gravity. Paper 8 has such results only in flat space.
- The leading constant in the law of paper 10, and the growth to a macroscopic size.
- An example as in paper 11 whose data determine the solution, and the behaviour of the apparent horizon between its two stages.

**What no human has checked.** The proofs in the papers, the programs, the comparison with the literature, and whether the statements in
Lean say what the papers say. At this date neither an expert nor the author has worked through the proofs. The formal proofs were checked
step by step by Lean. A second program checked the main theorems and everything that they use. Neither can judge the meaning of a statement.
Papers 3 and 6 to 11 have no formal proofs of their own, and no theorem of papers 4 and 5 as a whole has one. One bound in paper 10, and with it the
number 36.4, depends on a program in ball arithmetic; a session that had not written the program read it line by line and ran it again with the same result. The inequalities
in paper 11 depend on two interval programs by the same AI system, which share the list of conditions and some formulas.
Reports of errors are welcome.
