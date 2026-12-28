import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ResponseDeterminations
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.PositiveBounds.OuterFringeGrowth
/-! # Flag determinations on the actual retained response rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open private liftedEvaluation_jet_nil_eq from Hilbert16.Blueprint.Pending.ResponseDeterminations

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

private theorem liftedJetValue_eq_of_function_eq
    {d : ℕ} {g₁ g₂ : LiftedFunction Tag d} {D₁ D₂ : Set ℂ} {input₁ input₂ : ℂ → ComplexSpace d}
    (same : g₁ = g₂) (E₁ : LiftedEvaluation g₁ D₁ input₁) (E₂ : LiftedEvaluation g₂ D₂ input₂)
    (marks : E₁.lift = E₂.lift) {z : ℂ} (inside₁ : z ∈ D₁) (inside₂ : z ∈ D₂)
    (point : input₁ z = input₂ z) : E₁.jet [] z = E₂.jet [] z := by
  subst g₂
  exact liftedEvaluation_jet_nil_eq E₁ E₂ marks inside₁ inside₂ point

/-- Two flag evaluations of the same logarithm at the same marked input
give the same determination value on their common tested band.
Source: 03-separation.tex:91–112,142–147; 04-calculus.tex:90–109,141–158. -/
theorem PacketFlagEvaluation.logarithmValue_eq_of_matched
    {C' : PacketCore Tag F n b} {R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (E : PacketFlagEvaluation C T) (E' : PacketFlagEvaluation C' U)
    (sign : Bool) (j l : Fin m) {z : ℂ}
    (first : z ∈ (T.geometry.room sign j).domain) (second : z ∈ (U.geometry.room sign j).domain)
    (same : C.logarithm sign j l = C'.logarithm sign j l)
    (mark : E.lift sign j = E'.lift sign j) (point : T.input z = U.input z) :
    (T.geometry.determination sign j).logarithm l z = (U.geometry.determination sign j).logarithm l z := by
  rw [← E.logarithm_identity sign j l z first, ← E'.logarithm_identity sign j l z second]
  apply liftedJetValue_eq_of_function_eq same _ _ _ first second point
  rwa [E.logarithm_lift, E'.logarithm_lift]

#print axioms PacketFlagEvaluation.logarithmValue_eq_of_matched

end Hilbert16.Blueprint
