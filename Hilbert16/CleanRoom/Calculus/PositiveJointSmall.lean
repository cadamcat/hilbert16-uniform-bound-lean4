import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedInputs
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedSource
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveJointPoint
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveSideCosineLevel
import Hilbert16.CleanRoom.Calculus.PositiveSideParts
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsRooms
/-! # Small errors and side cosines along the joint transport

Along a subsequence of inside points ready at the levels `q`, with certified tests at the points within bounds of
their geometry constants, side weights and polylogarithmic powers, eventually: the errors of the member and of the
response's member are at most `1 / 10`, the rates times the cosines at the sides of the member are at most `δ` at every
band, and so are those of the certified tests. The tests are ready at one level fixed by the bounds and `δ`, because
they carry the reference logarithms and rates of the members at the points (`exists_level_side_rate_cos`).
Source: `02-flags.tex:581–597,672–690`; `03-separation.tex:1080–1092,1211–1299`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
  Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b}

/-- Eventually along a subsequence of inside points ready at the levels `q`, read through certified tests within bounds:
small errors of the member and the response's member, and small side cosines of the member and of the tests. -/
theorem CoreConfiguration.eventually_joint_small (c : CoreConfiguration D continuation room words)
    {far : RateThreshold m} {sign : Bool} {j : Fin m} (i : ℕ → c.ι) (z : ℕ → ℂ) {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (inside : ∀ q, InsidePoint c.O far (i q, sign, j) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re)
    {C₁ : PacketCore Tag F n b} {R₁ : PacketRequest m n k b} (Tt : ℕ → PacketTest F n b R₁)
    (ET : ∀ q, PacketEvaluation C₁ (Tt q))
    (cert : ∀ q, CertifiedPointAt (c.A.test (i (ψ q))) (c.seed (i (ψ q))).lift (Tt q) (ET q) sign j (z (ψ q)))
    {K W : ℝ} {N : ℕ} (bounds : ∀ q, (Tt q).geometry.constant ≤ K ∧ (Tt q).geometry.sideWeight ≤ W ∧
      (Tt q).geometry.polylogPower ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q in atTop,
      (c.A.test (i (ψ q))).geometry.error.value (z (ψ q)).re ≤ 1 / 10 ∧
      (c.O.family.test (i (ψ q))).geometry.error.value (z (ψ q)).re ≤ 1 / 10 ∧
      (∀ l : Fin m, (c.A.test (i (ψ q))).path.rate l (z (ψ q)).re * Real.cos (lateralSign sign *
          (((c.A.test (i (ψ q))).geometry.determination sign l).logarithm l
            (atHeight sign (z (ψ q)).re (((c.A.test (i (ψ q))).geometry.room sign l).side (z (ψ q)).re))).im) ≤ δ) ∧
      ∀ l : Fin m, (Tt q).path.rate l (z (ψ q)).re * Real.cos (lateralSign sign *
          (((Tt q).geometry.determination sign l).logarithm l
            (atHeight sign (z (ψ q)).re (((Tt q).geometry.room sign l).side (z (ψ q)).re))).im) ≤ δ := by
  obtain ⟨Q, hQ⟩ := exists_level_side_rate_cos (F := F) K W N hδ
  have parts := hψ.tendsto_atTop.eventually ((c.eventually_side_parts hδ i (fun q => (z q).re) ready).and
    (c.eventually_seed_error i (fun q => (z q).re) ready))
  filter_upwards [parts, eventually_ge_atTop ⌈Q⌉₊] with q hq hqQ
  obtain ⟨sideOr, errA⟩ := hq
  set i₀ := i (ψ q) with hi₀
  set u := (z (ψ q)).re with hu
  have hzOr : z (ψ q) ∈ ((c.O.family.test i₀).geometry.room sign j).domain := (inside (ψ q)).1.1
  have hzOa : z (ψ q) ∈ ((c.A.test i₀).geometry.room sign j).domain := c.O.domain_subset i₀ sign j hzOr
  have hstOr : (c.O.family.test i₀).geometry.commonStart < u :=
    (c.O.family.test i₀).geometry.commonStart_lt_of_mem_room hzOr
  have hstOa : (c.A.test i₀).geometry.commonStart < u := (c.A.test i₀).geometry.commonStart_lt_of_mem_room hzOa
  obtain ⟨errOr, sides⟩ := sideOr hstOr
  obtain ⟨inputT, -, ratesT, logsT, hzT, errT, -⟩ := cert q
  refine ⟨errA hstOa, errOr, fun l => ?_, fun l => ?_⟩
  · have hstOrl : ((c.O.family.test i₀).geometry.room sign l).start < u := by
      rw [(c.O.family.test i₀).geometry.common_start]; exact hstOr
    have hstOal : ((c.A.test i₀).geometry.room sign l).start < u := by
      rw [(c.A.test i₀).geometry.common_start]; exact hstOa
    have sidesEq := (c.O.contours i₀ sign l u hstOrl hstOal).2
    have sidePt : atHeight sign u (((c.O.family.test i₀).geometry.room sign l).side u) ∈
        ((c.O.family.test i₀).geometry.room sign l).domain := ec_side_height_mem_band _ hstOrl
    have logEq := c.O.family_logarithm i₀ sign l _ sidePt
    rw [rate_eq_of_sameInputs (c.O.same_inputs i₀) l, ← sidesEq, ← logEq]
    exact (sides sign l).1
  · have hstT : (Tt q).geometry.commonStart < u := (Tt q).geometry.commonStart_lt_of_mem_room hzT
    have hstTl : ((Tt q).geometry.room sign l).start < u := by rw [(Tt q).geometry.common_start]; exact hstT
    have hQq : Q ≤ (ψ q : ℝ) := (Nat.le_ceil Q).trans
      (by exact_mod_cast (hqQ.trans (hψ.id_le q)))
    have readyT : (rateGapLevelThreshold m Q).Ready (Tt q).path u :=
      rateGapLevelThreshold_ready_of_at (fun l' => (logsT l').symm) (fun l' => (ratesT l').symm)
        (rateGapLevelThreshold_ready_mono hQq (ready (ψ q)))
    exact hQ (Tt q).path (Tt q).geometry (bounds q).1 (bounds q).2.1 (bounds q).2.2 u readyT
      (by linarith) sign l hstTl

#print axioms CoreConfiguration.eventually_joint_small

end Hilbert16.CleanRoom
