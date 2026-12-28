import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.MonomialFormula
/-!
# Independent formula evaluations of band monomials

The actual lifted band monomial realizes the current normalization formula
with all independent derivatives, on every original band evaluation.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- All independent jets of the current exponential are those of the
literal current-band normalization formula. Source: 04-calculus.tex:95–109,315–354. -/
def bandMonomialFormulaEvaluation (E : PacketEvaluation C T) (sign : Bool)
    (band : Fin m) (γ : Space m) :
    FormulaEvaluation E (PacketFormula.normalization sign band (fun i => -γ i))
      (T.geometry.room sign band).domain where
  atom_domains := by
    intro a ha
    obtain ⟨i, rfl⟩ := (normalization_atoms _ _ _ _).mp ha
    exact Subset.rfl
  jet := (bandMonomialEvaluation E sign band γ).jet
  local_formula := by
    intro z hz
    obtain ⟨W, room, _, hWz, htag, hcoverage⟩ :=
      bandMonomial_local_coverage E sign band γ z hz
    have hroom : T.input z ∈ room.domain := hcoverage z ⟨hWz, hz⟩
    refine ⟨room.domain, room.atomValues, room.domain_open, hroom, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨i, rfl⟩ := (normalization_atoms _ _ _ _).mp ha
      refine ⟨room.logarithm i,
        (room.logarithm_lift i).trans (htag.trans (E.logarithm_lift sign band i).symm),
        fun y hy => ((room.mem_domain y).mp hy).1 i, ?_⟩
      intro y _
      simp [CurrentRoom.atomValues, PacketAtom.function]
    · intro y _
      exact normalization_regular _ _ _ _ _
    · intro word
      have hformula :
          (PacketFormula.normalization sign band (fun i => -γ i)).eval room.atomValues =
            room.monomialValue γ := funext (room.monomial_formula γ)
      rw [hformula]
      exact evaluation_jet_at_representative (bandMonomialEvaluation E sign band γ) hz
        ⟨room, hroom, htag⟩ word

/-- The new lifted evaluation has the literal zeroth value in the old
current logarithms. No path derivative enters this identity. -/
theorem bandMonomialEvaluation_zeroth (E : PacketEvaluation C T) (sign : Bool)
    (band : Fin m) (γ : Space m) (z : ℂ) (hz : z ∈ (T.geometry.room sign band).domain) :
    (bandMonomialEvaluation E sign band γ).jet [] z =
      Complex.exp (-∑ i, (γ i : ℂ) * Complex.exp ((E.logarithm sign band i).jet [] z)) := by
  obtain ⟨W, room, _, hWz, htag, hcoverage⟩ :=
    bandMonomial_local_coverage E sign band γ z hz
  have hroom : T.input z ∈ room.domain := hcoverage z ⟨hWz, hz⟩
  have hvalue := evaluation_jet_at_representative
    (bandMonomialEvaluation E sign band γ) hz ⟨room, hroom, htag⟩ []
  change (bandMonomialEvaluation E sign band γ).jet [] z = room.monomialValue γ (T.input z)
    at hvalue
  rw [hvalue]
  apply congrArg Complex.exp
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  have hlog := evaluation_jet_at_representative (E.logarithm sign band i) hz
    ⟨room.logarithm i, ((room.mem_domain _).mp hroom).1 i,
      (room.logarithm_lift i).trans (htag.trans (E.logarithm_lift sign band i).symm)⟩ []
  exact congrArg (fun v : ℂ => (γ i : ℂ) * Complex.exp v) hlog.symm

/-- The zeroth formula value uses the actual geometric current scales of
the original test on its entire owning band. -/
theorem bandMonomialFormulaEvaluation_zeroth (E : PacketEvaluation C T) (sign : Bool)
    (band : Fin m) (γ : Space m) (z : ℂ) (hz : z ∈ (T.geometry.room sign band).domain) :
    (bandMonomialFormulaEvaluation E sign band γ).jet [] z =
      Complex.exp (-∑ i, (γ i : ℂ) * (T.geometry.determination sign band).scale i z) := by
  change (bandMonomialEvaluation E sign band γ).jet [] z = _
  rw [bandMonomialEvaluation_zeroth E sign band γ z hz]
  simp only [E.logarithm_identity sign band _ z hz, BandDetermination.scale]

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.bandMonomialFormulaEvaluation
#print axioms Hilbert16.PacketCalculus.bandMonomialEvaluation_zeroth
#print axioms Hilbert16.PacketCalculus.bandMonomialFormulaEvaluation_zeroth
