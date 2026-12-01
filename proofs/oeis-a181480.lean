import OMAStatements.S_oeis_a181480
import Mathlib.Tactic.NormNum

-- The same degree-one obstruction was previously posted in
-- https://github.com/lefttosolve2/open-math-agents/pull/103286.

open OMA.S_oeis_a181480

private def oneBox : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)

private theorem mem_oneBox (i j : ℕ) : (i, j) ∈ oneBox ↔ i = 0 ∧ j = 0 := by
  rw [oneBox, YoungDiagram.mem_ofRowLens]
  constructor
  · rintro ⟨hi, hj⟩
    have hi0 : i = 0 := by simpa using hi
    subst i
    exact ⟨rfl, by simpa using hj⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by decide, by decide⟩

private theorem oneBox_cells : oneBox.cells = {(0, 0)} := by
  ext c
  obtain ⟨i, j⟩ := c
  simp [mem_oneBox]

private def oneBoxTableau (entry : Fin 8) : SemistandardYoungTableau oneBox where
  entry i j := if (i, j) ∈ oneBox then entry.val else 0
  row_weak' := by
    intro i j j' hj hc
    have := (mem_oneBox i j').mp hc
    omega
  col_strict' := by
    intro i i' j hi hc
    have := (mem_oneBox i' j).mp hc
    omega
  zeros' hc := if_neg hc

private theorem oneBoxTableau_at_cell (entry : Fin 8) :
    oneBoxTableau entry 0 0 = entry.val := by
  change (if (0, 0) ∈ oneBox then entry.val else 0) = entry.val
  rw [if_pos ((mem_oneBox 0 0).mpr ⟨rfl, rfl⟩)]

private def oneBoxTerm (entry : Fin 8) : Terms 1 := by
  refine ⟨(oneBox, fun i => if i = entry then 1 else 0), ?_, ?_, ?_⟩
  · simp [oneBox_cells]
  · rw [oneBox, YoungDiagram.rowLens_ofRowLens_eq_self (by simp)]
    decide
  · refine ⟨oneBoxTableau entry, ?_, ?_⟩
    · intro c hc
      rw [oneBox_cells] at hc
      rcases Finset.mem_singleton.mp hc with rfl
      simpa only [oneBoxTableau_at_cell] using entry.isLt
    · intro i
      rw [oneBox_cells, Finset.filter_singleton]
      by_cases h : i = entry
      · subst i
        simp [oneBoxTableau_at_cell]
      · have hv : entry.val ≠ i.val := fun e => h (Fin.ext e.symm)
        simp [h, hv, oneBoxTableau_at_cell]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a181480.main) := by
  intro h
  have ha : a 0 = 1 := by
    simp [a, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv]
  have hq : (Nat.card (Terms 1) : ℚ) = 1 := (h 1 (by decide)).symm.trans ha
  have hc : Nat.card (Terms 1) = 1 := by exact_mod_cast hq
  have : Subsingleton (Terms 1) := (Nat.card_eq_one_iff_unique.mp hc).1
  have heq := congrArg (fun p : Terms 1 => p.val.2 0)
    (Subsingleton.elim (oneBoxTerm 0) (oneBoxTerm 1))
  norm_num [oneBoxTerm] at heq
