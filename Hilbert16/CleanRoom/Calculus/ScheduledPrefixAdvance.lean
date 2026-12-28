import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixCollision
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixRing
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixStep
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Fixing the next prefix of a coefficient calculation

At the next depth the retained array and the finitely many remaining
inputs only need their zero fibers over the selected prefix. Intersect
these requirements once. All subsequent coefficients may be chosen
with this requirement fixed.
Source: `03-separation.tex:132–147,1207–1255`,
`04-calculus.tex:245–306,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Filter

variable {m q s : ℕ} {R : Type*} [CommRing R] {ι : Type*}
  {H : ℕ → Filter ι} {D : ι → Subring R} {X Y : CoefficientArray m R} {ρ : ArrayRules m q R}
  {v : R}

def fixPrefix (H : ℕ → Filter ι) (s : ℕ) (Z : Set ι) : ℕ → Filter ι :=
  Function.update H (s + 1) (𝓟 Z)

theorem PrefixAt.advance (h : PrefixAt s H D X) :
    ∃ U ∈ H (s + 1), ∀ Z ⊆ U, PrefixAt (s + 1) (fixPrefix H s Z) D X := by
  obtain ⟨E, hE, x⟩ := h
  refine ⟨E (s + 1) 0, hE _ _, fun Z sub =>
    ⟨Function.update E (s + 1) (fun _ => Z), ?_, ?_⟩⟩
  · intro p γ
    by_cases eq : p = s + 1
    · subst p
      simp only [fixPrefix, Function.update_self, mem_principal]
      exact Subset.rfl
    · simp only [fixPrefix, Function.update_of_ne eq]
      exact hE _ _
  · intro ν zero i all
    refine x ν (cut_zero_earlier zero (Nat.le_succ _)) i (fun p => ?_)
    by_cases eq : p = s + 1
    · subst p
      rw [zero]
      exact sub (by simpa only [Function.update_self] using all (s + 1))
    · simpa only [Function.update_of_ne eq] using all p

theorem CommonInput.advance (h : CommonInput H D v) (s : ℕ) :
    ∃ U ∈ H (s + 1), ∀ Z ⊆ U, CommonInput (fixPrefix H s Z) D v := by
  obtain ⟨E, hE, x⟩ := h
  refine ⟨E (s + 1), hE _, fun Z sub => ⟨Function.update E (s + 1) Z, ?_, ?_⟩⟩
  · intro p
    by_cases eq : p = s + 1
    · subst p
      simp only [fixPrefix, Function.update_self, mem_principal]
      exact Subset.rfl
    · simp only [fixPrefix, Function.update_of_ne eq]
      exact hE _
  · intro i all
    refine x i (fun p => ?_)
    by_cases eq : p = s + 1
    · subst p
      exact sub (by simpa only [Function.update_self] using all (s + 1))
    · simpa only [Function.update_of_ne eq] using all p

theorem PrefixInputs.advance (input : PrefixInputs ρ v s H D)
    {j : Fin m} (level : j.val = s) (h : PrefixAt s H D X) (a : ℝ) :
    ∃ U ∈ H (s + 1), PrefixInputs ρ v (s + 1) (fixPrefix H s U) D ∧
      PrefixAt (s + 1) (fixPrefix H s U) D ((ρ.solve v).step j a X) := by
  classical
  have slice : PrefixAt s H D ((ρ.solve v).step j a X) := by
    obtain ⟨E, hE, x⟩ := (input.step level h a).2
    exact ⟨E, hE, fun ν _ => x ν⟩
  obtain ⟨step, stepMem, stepPaid⟩ := slice.advance
  obtain ⟨recip, recipMem, recipPaid⟩ := input.leading.advance s
  choose eq eqMem eqPaid using fun r => (input.equation r).advance
  let I := {j : Fin m // s + 1 ≤ j.val}
  choose sym symMem symPaid using fun (i : I) r => (input.symbol i.val (Nat.le_of_succ_le i.property) r).advance
  let U := (step ∩ recip) ∩ ((⋂ r, eq r) ∩ ⋂ i : I, ⋂ r, sym i r)
  have active : U ∈ H (s + 1) := inter_mem (inter_mem stepMem recipMem)
    (inter_mem (iInter_mem.mpr eqMem) (iInter_mem.mpr fun i => iInter_mem.mpr (symMem i)))
  refine ⟨U, active, ⟨input.scalar, input.deriv, ?_, input.first, ?_,
    recipPaid U (fun _ hz => hz.1.2)⟩, stepPaid U fun _ hz => hz.1.1⟩
  · intro i late r
    exact symPaid ⟨i, late⟩ r U (fun _ hz => mem_iInter.mp (mem_iInter.mp hz.2.2 ⟨i, late⟩) r)
  · intro r
    exact eqPaid r U (fun _ hz => mem_iInter.mp hz.2.1 r)

#print axioms PrefixAt.advance
#print axioms CommonInput.advance
#print axioms PrefixInputs.advance

end Hilbert16.CleanRoom.Series
