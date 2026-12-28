import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveSidePlacement
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonSideCosine
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonTails
import Hilbert16.RequestRooms.AngularRooms
/-! # The side cosine along points ready at increasing levels

Along a controlled family whose rate comparisons are rate and gap expressions and whose side weights are bounded, the
rate times the cosine of the band phase at the side tends to zero at the side points of members at points ready at the
levels `q`: the uniform side estimate holds along the ready filter of the family reindexed by the sequence, and the
levels eventually meet its threshold. For a configuration this applies to its response: the side weights of the
family are the common side parameter of its angular rooms. Source: `02-flags.tex:581–597,672–690`;
`03-separation.tex:44–50`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison
  Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- Along members of a controlled family at points ready at the levels `q`, eventually the rate times the cosine of
the band phase at the side is at most any given `δ > 0` at every band whose room starts before the point.
Source: `02-flags.tex:581–597,672–690`. -/
theorem eventually_side_rate_cos_of_level {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (rateGap : ∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) {W : ℝ}
    (hW : ∀ i, (A.test i).geometry.sideWeight ≤ W) {δ : ℝ} (hδ : 0 < δ) (i : ℕ → ι) (u : ℕ → ℝ)
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (i q)).path (u q)) :
    ∀ᶠ q in atTop, ∀ sign (j : Fin m), ((A.test (i q)).geometry.room sign j).start < u q →
      (A.test (i q)).path.rate j (u q) * Real.cos (lateralSign sign *
        (((A.test (i q)).geometry.determination sign j).logarithm j
          (atHeight sign (u q) (((A.test (i q)).geometry.room sign j).side (u q)))).im) ≤ δ := by
  have h := Side.uniform_side_rate_cos (A.reindex i) (fun q => ((A.reindex i).test q).geometry) (fun q => rfl)
    (A.reindex i).geometry_error (A.reindex i).geometry_bound (fun q => hW (i q)) (A.reindex i).polylog_bound
    (fun q v hv => (A.reindex i).geometry_error_bound q v (((A.reindex i).test q).cut_lt_of_commonStart_lt hv).le)
    hδ
  obtain ⟨H, gate, -, hH⟩ := (mem_readyFilter_iff (A.reindex i)).mp h
  have hgap : ∀ e ∈ H.comparisons, RateGapExpression e.1 := fun e he => by
    obtain ⟨t, ht, heq⟩ := gate e he
    rw [heq]
    exact rateGap t ht
  obtain ⟨q₀, hq₀⟩ := exists_level_ready (F := F) hgap
  filter_upwards [eventually_ge_atTop ⌈q₀⌉₊] with q hq sign j hstart
  have hcs : ((A.reindex i).test q).geometry.commonStart < u q := by
    have h' := hstart
    rw [(A.test (i q)).geometry.common_start] at h'
    exact h'
  -- the family's threshold reads no anchor clock, so its own clock positions ask nothing
  have hmem := hH q (u q) hcs (fun e he hclock => by
      have hfree := (rateGap e he).clockFree
      rw [hclock] at hfree
      simp [RateExpression.ClockFree] at hfree)
    (hq₀ q (le_trans (Nat.le_ceil q₀) (by exact_mod_cast hq)) _ _ (ready q))
  simp only [Set.mem_ofPred_eq] at hmem
  exact hmem sign j hstart

variable {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b}

/-- The same on the response of a configuration, at members and points of its family ready at the levels `q`.
Source: `02-flags.tex:581–597,672–690`; `03-separation.tex:44–50`. -/
theorem CoreConfiguration.eventually_side_rate_cos (c : CoreConfiguration D continuation room words) {δ : ℝ}
    (hδ : 0 < δ) (i : ℕ → c.ι) (u : ℕ → ℝ)
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (u q)) :
    ∀ᶠ q in atTop, ∀ sign (j : Fin m), ((c.O.family.test (i q)).geometry.room sign j).start < u q →
      (c.O.family.test (i q)).path.rate j (u q) * Real.cos (lateralSign sign *
        (((c.O.family.test (i q)).geometry.determination sign j).logarithm j
          (atHeight sign (u q) (((c.O.family.test (i q)).geometry.room sign j).side (u q)))).im) ≤ δ := by
  obtain ⟨p, _, hp⟩ := c.angular
  refine eventually_side_rate_cos_of_level c.O.family (fun e he => ?_) (W := p.side) (fun i => ?_) hδ i u
    (fun q => (c.O.ready_iff (i q) _ (u q)).mpr (ready q))
  · obtain ⟨t, ht, heq⟩ := c.O.family_threshold_expressions e he
    rw [heq]
    exact c.rateGap t ht
  · rw [c.O.side_weight i]
    exact (hp i).2.1.le

#print axioms eventually_side_rate_cos_of_level
#print axioms CoreConfiguration.eventually_side_rate_cos

end Hilbert16.CleanRoom
