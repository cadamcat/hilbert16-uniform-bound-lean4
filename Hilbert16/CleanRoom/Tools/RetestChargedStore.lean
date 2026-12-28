import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.ChargeRows
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.RetestCollectedExponents
import Hilbert16.CleanRoom.Tools.RetestNamedTable
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The charged divisors of a retested formula store

On the retained node map, collected negative exponents have the
same order and read the earlier actual named monomials. Each row
factor is bounded by the principal divisor on the retested flag.
Source: `05-elimination.tex:264–289,305–316`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Factors

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {d n m k D N M K : ℕ} {F : FlagSignature m k} {G : FlagSignature M K}
  (s : Fin d → Fin D) (o : Fin n → Fin N) (u : Fin k → Fin K) (q : Fin m ↪o Fin M)

private theorem extend_neg (ν : Space m) : extendScaleCoefficient q (-ν) = -extendScaleCoefficient q ν := by
  funext j
  by_cases retained : j ∈ range q
  · obtain ⟨i,rfl⟩ := retained
    simp
  · simp [extendScaleCoefficient_new _ _ _ retained]

private theorem negative_retained (ν : Space m) (neg : exponentOfCoordinates M (extendScaleCoefficient q ν) < 0) :
    exponentOfCoordinates m ν < 0 := by
  have order : raiseExponentAdd q (exponentOfCoordinates m ν) =
      exponentOfCoordinates M (extendScaleCoefficient q ν) := by
    change raiseExponent q _ = _
    rw [raiseExponent,exponentCoordinates_ofCoordinates]
  rw [← order,← map_zero (raiseExponentAdd q)] at neg
  exact (raiseExponent_strictMono q).lt_iff_lt.mp neg

/-- The actual new charged factors follow from bounds on the old
charges transported to the new scales. -/
theorem charge_retested_store (f : PacketFormula d n m k) (old new : List Instruction)
    (names : ∀ i, named M new (s i).val = (named m old i.val).map (extendScaleCoefficient q))
    {L K' : ℕ} {H : FlagSignature L K'} (A : FlagSequence H) (dim : M = L)
    (a : ℕ → Space M) (ρ : ℕ → ℝ) (read : ∀ i j, a i j = A.scale i (Fin.cast dim j))
    (paid : ∀ γ ∈ charge F old (.absorb f), moderate (extendScaleCoefficient q γ) a ρ) :
    ∀ γ ∈ charge G new (.absorb (f.map s o u (extendScaleCoefficient q))), moderate γ a ρ := by
  intro γ member
  simp only [charge,Fin.cast_refl,Function.comp_id] at member
  change γ ∈ (((f.map s o u (extendScaleCoefficient q)).expose (named M new)).exponents.flatMap
    fun ν => costs G ν) at member
  rw [PacketFormula.expose_retest s o u q f names, PacketFormula.exponents_retest] at member
  obtain ⟨ν', mem, γmem⟩ := List.mem_flatMap.mp member
  obtain ⟨ν, seen, rfl⟩ := List.mem_map.mp mem
  by_cases neg : exponentOfCoordinates M (extendScaleCoefficient q ν) < 0
  · have oldNeg := negative_retained q ν neg
    have original : -ν ∈ charge F old (.absorb f) := by
      simp only [charge,Fin.cast_refl,Function.comp_id]
      apply List.mem_flatMap.mpr
      refine ⟨ν, seen, ?_⟩
      simp [costs,oldNeg]
    have principal := paid (-ν) original
    rw [extend_neg] at principal
    rw [costs, if_pos neg] at γmem
    rcases List.mem_cons.mp γmem with rfl | row
    · exact principal
    · have positive : moderate (extendScaleCoefficient q ν) a ρ := by
        simpa only [neg_neg] using principal.neg
      exact positive.rows A dim read row
  · simp [costs,neg] at γmem

#print axioms charge_retested_store

end Hilbert16.CleanRoom.Factors
