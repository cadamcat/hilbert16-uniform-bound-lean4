import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedCleanup
/-! # Cleaned transitions at marked representatives -/

noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.ExponentialMonomial Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.Series
open Hilbert16.PacketCalculus (transitionWeightJet_congr_logarithm)
open Hilbert16.PacketCalculus.SourceAlgebra (transitionFormula_jet_eq_on)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {ι : Type}

/-- At a common input, agreement of germs gives agreement of the independent
jets even when the two evaluations use different marks.
Source: `04-calculus.tex:90–109,223–241`. -/
theorem liftedEvaluation_jet_eq_of_sameGerm {Lift : Type} {d : ℕ} {g : LiftedFunction Lift d}
    {D D' : Set ℂ} {input input' : ℂ → ComplexSpace d}
    (E : LiftedEvaluation g D input) (E' : LiftedEvaluation g D' input') {z : ℂ}
    (inside : z ∈ D) (inside' : z ∈ D') (same : input z = input' z)
    (germ : SameGermAt g E.lift E'.lift (input z)) (word : List (ComplexDerivativeSlot d)) :
    E.jet word z = E'.jet word z := by
  obtain ⟨parent, jets⟩ := E.representative_at inside rfl rfl
  obtain ⟨target, jets'⟩ := E'.representative_at inside' rfl same.symm
  obtain ⟨there, sameGerm⟩ := germ parent
  have near := sameGerm.trans (representative_germ there target)
  exact (jets word).trans ((complexIndependentJet_eventuallyEq near word).eq_of_nhds.trans (jets' word).symm)

end Hilbert16.CleanRoom.PositiveAnalytic
