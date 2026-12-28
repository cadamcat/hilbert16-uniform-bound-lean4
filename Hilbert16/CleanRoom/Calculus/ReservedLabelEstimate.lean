import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.InnerPowerPlacement
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveSequential
/-! # The value estimate of a label beyond a cut -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.Cleanup

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- At each level keep the comparison threshold of the response, and add the common rate and gap bounds. -/
def leafThreshold (H : RateThreshold m) (q : ℕ) : RateThreshold m :=
  ⟨H.comparisons ++ (rateGapLevelThreshold m (q : ℝ)).comparisons⟩

/-- Raising the level keeps readiness at the earlier level. -/
theorem leafThreshold_ready_mono {H : RateThreshold m} {q q' : ℕ} (hqq : q ≤ q')
    {P : FreePath F} {u : ℝ} (h : (leafThreshold H q').Ready P u) :
    (leafThreshold H q).Ready P u := by
  intro e he
  rcases List.mem_append.mp he with fromH | levels
  · exact h e (List.mem_append_left _ fromH)
  · exact rateGapLevelThreshold_ready_mono (by exact_mod_cast hqq)
      (fun a ha => h a (List.mem_append_right _ ha)) e levels

/-- The raw value estimate at a prescribed distance past the cut. -/
def LabelValueDecayInnerPastPowerFrom (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (sign : Bool) (p : Fin m) (label : PacketLabel m) (θ A₁ K₁ c₀ K₀ : ℝ) (H₀ : RateThreshold m) (cut : ι → ℝ) (D₀ : ℝ) : Prop :=
  ∀ i, ∀ z ∈ (A.test i).admittedRegion H₀ sign p .fringe, cut i + D₀ ≤ z.re →
    InnerVerticalAt (A.test i) θ A₁ K₁ sign p z →
      ‖((E i).raw sign label).jet [] z‖ ≤ K₀ * Real.exp (-c₀ * (A.test i).path.joinCost p z.re)

/-- The decay of the raw at one label in value on the inner part at a power, past the distance `D₀` from the cuts
(named leaf): on the owning fringe of band `p` of the family past `H₀`, at the points at least `D₀` past the cut of
their member, in the inner part at `θ`, `A₁` and the power `K₁`, the raw at the label has value at most
`K₀ exp (-c₀ V_p)`. -/
def LabelValueDecayInnerPastPower (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (sign : Bool) (p : Fin m) (label : PacketLabel m) (θ A₁ K₁ c₀ K₀ : ℝ) (H₀ : RateThreshold m) (D₀ : ℝ) : Prop :=
  LabelValueDecayInnerPastPowerFrom A E sign p label θ A₁ K₁ c₀ K₀ H₀
    (fun i => (A.test i).workingAnchor - R.backstep) D₀

end Hilbert16.CleanRoom.Cleanup
