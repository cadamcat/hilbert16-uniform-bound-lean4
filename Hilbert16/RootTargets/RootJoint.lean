import Mathlib.Topology.MetricSpace.Thickening
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.ReindexedTests
import Hilbert16.RootTargets.RootColumns
import Hilbert16.Blueprint.Pending.BackstepFamilyBounds
import Hilbert16.RootTargets.RootUniform
import Hilbert16.RootTargets.RootSupply
import Hilbert16.Blueprint.Pending.IndependentAnchorDivergence
/-
Joint family, backstep enlargement and chosen-proxy goodness.

A jointly selected family carries its own request, tests, evaluations and
differentiated bounds together with uniform powers, side weight, epsilon
and anchor agreement with one anchor supply. Uniform bounds,
backstep enlargement and evaluation transport are request-independent, so
every step below works on an arbitrary request; only the differentiated
bound transport through ordinary metadata changes and the retained-state
supply for the enlarged request stay as named external inputs.

The backstep is fixed in the root request before the family: it clears
`rateConstant * log 4 + safeIntervalLength + 1` for the request-independent real
rate constant of the packet data. The enlargement below therefore keeps the
request's backstep, and every test keeps its path, anchor, ordinary data and
geometry.
The chosen analytic package and its goodness (narrowing start, eligibility,
fractional height, barrier and frontier) live on that same enlarged family.
Source: 03-separation.tex:91–112,321–433,807–817,888–898,1335–1374;
04-calculus.tex:34–77.
-/
noncomputable section

namespace Hilbert16.RootTargets

open Set Filter
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A jointly selected family for one anchor supply: its own request, tests,
evaluations and differentiated bounds with uniform powers, side weight,
epsilon and anchor agreement with a sub-indexed tail of
the supply. This is the consumer-side interface for the family-uniform
repair: anchor equality alone does not supply the uniform fields.
Source: PacketData.lean:221; 04-calculus.tex:34–42. -/
structure RootJointFamily {D : PacketData C}
    {targets : PacketTargets C (D.plan (rootRequest D)).working}
    (S : RootAnchorSupply D targets) where
  Rq : PacketRequest m n k b
  idx : ℕ → ℕ
  idx_strict : StrictMono idx
  A : ControlledPacketTests F b Rq ℕ
  E : ∀ q, PacketEvaluation C (A.test q)
  B : DifferentiatedPacketBounds A E
  polylogPower : ℕ
  polylog_bound : ∀ q, (A.test q).geometry.polylogPower ≤ polylogPower
  bufferPower : ℕ
  buffer_bound : ∀ q, (A.test q).geometry.bufferPower ≤ bufferPower
  sideWeight : ℝ
  side_weight_bound : ∀ q, (A.test q).geometry.sideWeight ≤ sideWeight
  epsilon : Fin m → ℝ
  epsilon_positive : ∀ j, 0 < epsilon j
  epsilon_fixed : ∀ q j, (A.test q).geometry.epsilon j = epsilon j
  rateConstant : ℝ
  rateConstant_positive : 0 < rateConstant
  rate_bound : ∀ q (i : Fin m) u, (A.test q).geometry.commonStart < u →
    (A.test q).path.referenceLog i u ≤ rateConstant * (A.test q).path.rate i u
  backstep_gap : rateConstant * Real.log 4 + Rq.safeIntervalLength + 1 ≤ Rq.backstep
  hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ Rq.labels
  hzeroth : [] ∈ Rq.derivatives
  hfirst : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ Rq.derivatives
  hsideweight : leadingSideWeight F ≤ Rq.minimumSideWeight
  hjetorder : 2 ≤ Rq.jetOrder
  anchor_eq : ∀ q, (A.test q).workingAnchor =
    (S.tests.family.test (idx q)).workingAnchor
  input_eq : ∀ q, (A.test q).input = (S.tests.family.test (idx q)).input
  lift_eq : ∀ q, (E q).lift = (S.tests.evaluation (idx q)).lift
  anchor_room : ∀ q sign, (((A.test q).workingAnchor : ℝ) : ℂ) ∈
    ((A.test q).geometry.room sign C.firstBand).domain
  target_room : ∀ q, (fun j => (targets.point (S.tests.subsequence (idx q))
    (Fin.castAdd k j) : ℂ)) ∈ Rq.ordinary.smaller

/-- The uniform width and collar estimates use the original threshold.
The common start is the left endpoint of every room in the test.
Source: 03-separation.tex:91–112,174–205,1335–1392 and 04-calculus.tex:36–57. -/
def jointRaisedUniform {Rq : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b Rq ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E)
    (polylogPower : ℕ)
    (hpolylog : ∀ i, (A.test i).geometry.polylogPower ≤ polylogPower)
    (bufferPower : ℕ)
    (hbuffer : ∀ i, (A.test i).geometry.bufferPower ≤ bufferPower)
    (sideWeight : ℝ)
    (hside : ∀ i, (A.test i).geometry.sideWeight ≤ sideWeight)
    (epsilon : Fin m → ℝ)
    (hepsilon_pos : ∀ j, 0 < epsilon j)
    (hepsilon : ∀ i j, (A.test i).geometry.epsilon j = epsilon j)
    (hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ Rq.labels)
    (hzeroth : [] ∈ Rq.derivatives)
    (hfirst : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ Rq.derivatives)
    (hsideweight : leadingSideWeight F ≤ Rq.minimumSideWeight)
    (hjetorder : 2 ≤ Rq.jetOrder) :
    Σ' (B' : DifferentiatedPacketBounds A E), FirstBandUniformData A E B' := by
  classical
  let ε0 := (Finset.univ : Finset (Fin m)).inf'
    ⟨C.firstBand, Finset.mem_univ _⟩ epsilon
  have hεpos : 0 < ε0 :=
    (Finset.lt_inf'_iff _).mpr fun j _hj => hepsilon_pos j
  have hsidePower := exists_side_width_power (F := F)
    (Bpow := bufferPower) (C := A.commonBound)
  let Ws := Classical.choose hsidePower
  have hWs : ∀ {P : FreePath F} (G : AngularGeometry P),
      G.constant ≤ A.commonBound → G.bufferPower ≤ bufferPower →
      ∀ (sign : Bool) (j : Fin m) (u : ℝ), (G.room sign j).start < u →
        1 / ((1 + P.referenceLog j u) ^ Ws * P.rate j u) ≤
          (G.room sign j).sideWidth u :=
    Classical.choose_spec hsidePower
  have hcollarPower := exists_collar_width_power_uniform (F := F)
    (C := A.commonBound) (ε0 := ε0) (Ppow := polylogPower)
    A.commonBound_positive hεpos
  let Wc := Classical.choose hcollarPower
  have hWc : ∀ {P : FreePath F} (G : AngularGeometry P),
      G.constant ≤ A.commonBound → G.polylogPower ≤ polylogPower →
      (∀ j, ε0 ≤ G.epsilon j) →
      ∀ (sign : Bool) (j : Fin m) (u : ℝ), (G.room sign j).start < u →
        1 / ((1 + P.referenceLog j u) ^ Wc * P.rate j u) ≤
          (G.room sign j).collarWidth u :=
    Classical.choose_spec hcollarPower
  exact ⟨B, {
    raw_root := hlabel
    zeroth := hzeroth
    first := hfirst
    polylogPower := polylogPower
    polylog_bound := hpolylog
    bufferPower := bufferPower
    buffer_bound := hbuffer
    sideWeight := sideWeight
    side_weight_bound := hside
    leading_buffer := fun i r child hfree hlt hpos hzero =>
      leading_buffer_of_sideWeight F (A.test i).geometry
        (hsideweight.trans (A.test i).side_weight_guard)
        r child hfree hlt hpos hzero
    epsilon := epsilon
    epsilon_positive := hepsilon_pos
    epsilon_fixed := hepsilon
    second_order := by
      intro i
      have horder := (A.test i).geometry_order
      exact le_trans (le_trans hjetorder (Nat.le_add_right _ _)) horder
    widthPower := max Ws Wc
    room_widths := by
      intro i sign j u hstart _
      have hstartRoom : ((A.test i).geometry.room sign j).start < u := by
        rwa [(A.test i).geometry.common_start]
      have hside := hWs (A.test i).geometry (A.geometry_bound i) (hbuffer i)
        sign j u hstartRoom
      have hεle : ∀ j', ε0 ≤ (A.test i).geometry.epsilon j' := by
        intro j'
        rw [hepsilon i j']
        exact Finset.inf'_le epsilon (Finset.mem_univ j')
      have hcollar := hWc (A.test i).geometry (A.geometry_bound i) (hpolylog i)
        hεle sign j u hstartRoom
      have href : 1 < (A.test i).path.referenceLog j u :=
        (A.test i).geometry.reference_positive sign j j u hstartRoom
      have hbase : (1 : ℝ) ≤ 1 + (A.test i).path.referenceLog j u := by linarith
      have hrate : 0 < (A.test i).path.rate j u :=
        (A.test i).geometry.rates_positive sign j u hstartRoom
      exact ⟨one_div_reference_antitone (P := (A.test i).path) hbase hrate
          (le_max_left _ _) hside,
        one_div_reference_antitone (P := (A.test i).path) hbase hrate
          (le_max_right _ _) hcollar⟩
    marginConstant := A.commonBound
    marginConstant_positive := A.commonBound_positive
    side_margin := fun i sign j u hu _ =>
      controlled_good_collar_margin A epsilon hepsilon i sign j u
        (by rwa [(A.test i).geometry.common_start])
  }⟩

/-- The backstep of the root family: the request's own backstep, which was
fixed before the family and already clears the reduction length.
Source: 03-separation.tex:1378–1395. -/
def jointTargetBackstep {D : PacketData C}
    {targets : PacketTargets C (D.plan (rootRequest D)).working}
    {S : RootAnchorSupply D targets} (J : RootJointFamily S) : ℝ :=
  J.Rq.backstep

/-- The chosen backstep is the request's backstep. -/
theorem jointTargetBackstep_le {D : PacketData C}
    {targets : PacketTargets C (D.plan (rootRequest D)).working}
    {S : RootAnchorSupply D targets} (J : RootJointFamily S) :
    J.Rq.backstep ≤ jointTargetBackstep J :=
  le_refl _

/-- Every room already starts at the request's backstep. -/
def jointTailCount {D : PacketData C}
    {targets : PacketTargets C (D.plan (rootRequest D)).working}
    {S : RootAnchorSupply D targets} (_J : RootJointFamily S) : ℕ := 0

/-- The tail shift into joint indices. -/
def jointTailShift {D : PacketData C}
    {targets : PacketTargets C (D.plan (rootRequest D)).working}
    {S : RootAnchorSupply D targets} (J : RootJointFamily S) : ℕ → ℕ :=
  fun q => q + jointTailCount J

/-- The tail family: the same tests, evaluations and constants on the tail
sub-index. -/
def jointTailFamily {D : PacketData C}
    {targets : PacketTargets C (D.plan (rootRequest D)).working}
    {S : RootAnchorSupply D targets} (J : RootJointFamily S) :
    ControlledPacketTests F b J.Rq ℕ :=
  J.A.reindex (jointTailShift J)

/-- Tail evaluations. -/
def jointTailEvals {D : PacketData C}
    {targets : PacketTargets C (D.plan (rootRequest D)).working}
    {S : RootAnchorSupply D targets} (J : RootJointFamily S) :
    ∀ q, PacketEvaluation C ((jointTailFamily J).test q) :=
  fun q => J.E (jointTailShift J q)

/-- The enlarged tests. -/
def jointEnlargeTests {D : PacketData C}
    {targets : PacketTargets C (D.plan (rootRequest D)).working}
    {S : RootAnchorSupply D targets} (J : RootJointFamily S) :
    ℕ → PacketTest F n b
      (J.Rq.withBackstep (jointTargetBackstep J) (jointTargetBackstep_le J)) :=
  fun q => J.A.test (jointTailShift J q)

/-- Agreement of each enlarged test with its tail member. -/
theorem jointEnlarge_spec {D : PacketData C}
    {targets : PacketTargets C (D.plan (rootRequest D)).working}
    {S : RootAnchorSupply D targets} (J : RootJointFamily S) (q : ℕ) :
    (jointEnlargeTests J q).path =
      (J.A.test (jointTailShift J q)).path ∧
    (jointEnlargeTests J q).workingAnchor =
      (J.A.test (jointTailShift J q)).workingAnchor ∧
    (jointEnlargeTests J q).ordinary.domain =
      (J.A.test (jointTailShift J q)).ordinary.domain ∧
    (jointEnlargeTests J q).ordinary.value =
      (J.A.test (jointTailShift J q)).ordinary.value ∧
    (jointEnlargeTests J q).ordinary.real_reference =
      (J.A.test (jointTailShift J q)).ordinary.real_reference ∧
    HEq (jointEnlargeTests J q).geometry
      (J.A.test (jointTailShift J q)).geometry := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, HEq.rfl⟩

/-- Enlarged inputs agree: only ordinary value and free logarithm are read. -/
theorem jointEnlarge_input_eq {D : PacketData C}
    {targets : PacketTargets C (D.plan (rootRequest D)).working}
    {S : RootAnchorSupply D targets} (J : RootJointFamily S) (q : ℕ) :
    (jointEnlargeTests J q).input =
      (J.A.test (jointTailShift J q)).input := by
  funext z
  dsimp [PacketTest.input]
  rw [(jointEnlarge_spec J q).2.2.2.1, (jointEnlarge_spec J q).1]

/-- Geometry powers survive heterogeneous equality. -/
theorem jointEnlarge_polylog_eq {D : PacketData C}
    {targets : PacketTargets C (D.plan (rootRequest D)).working}
    {S : RootAnchorSupply D targets} (J : RootJointFamily S) (q : ℕ)
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2) :
    G1.polylogPower = G2.polylogPower := by
  subst hp
  cases hg
  rfl

/-- Geometry buffer powers survive heterogeneous equality. -/
theorem jointEnlarge_buffer_eq {D : PacketData C}
    {targets : PacketTargets C (D.plan (rootRequest D)).working}
    {S : RootAnchorSupply D targets} (J : RootJointFamily S) (q : ℕ)
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2) :
    G1.bufferPower = G2.bufferPower := by
  subst hp
  cases hg
  rfl

/-- Geometry side weights survive heterogeneous equality. -/
theorem jointEnlarge_sideWeight_eq {D : PacketData C}
    {targets : PacketTargets C (D.plan (rootRequest D)).working}
    {S : RootAnchorSupply D targets} (J : RootJointFamily S) (q : ℕ)
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2) :
    G1.sideWeight = G2.sideWeight := by
  subst hp
  cases hg
  rfl

/-- Geometry epsilons survive heterogeneous equality. -/
theorem jointEnlarge_epsilon_eq {D : PacketData C}
    {targets : PacketTargets C (D.plan (rootRequest D)).working}
    {S : RootAnchorSupply D targets} (J : RootJointFamily S) (q : ℕ)
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2)
    (j : Fin m) : G1.epsilon j = G2.epsilon j := by
  subst hp
  cases hg
  rfl

/-- Geometry common starts survive heterogeneous equality. -/
theorem jointEnlarge_commonStart_eq
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2) :
    G1.commonStart = G2.commonStart := by
  subst hp
  cases hg
  rfl

/-- Reindex the original controlled tests at the unchanged backstep. -/
def jointEnlargeFamily {D : PacketData C}
    {targets : PacketTargets C (D.plan (rootRequest D)).working}
    {S : RootAnchorSupply D targets} (J : RootJointFamily S) :
    ControlledPacketTests F b
      (J.Rq.withBackstep (jointTargetBackstep J) (jointTargetBackstep_le J)) ℕ :=
  jointTailFamily J

/-- The selected backstep is unchanged, so the enlarged family uses the
original evaluations on the same tests. Source: 03-separation.tex:91–112,1335–1374. -/
def jointEnlargeEvals {D : PacketData C}
    {targets : PacketTargets C (D.plan (rootRequest D)).working}
    {S : RootAnchorSupply D targets} (J : RootJointFamily S) :
    ∀ q, PacketEvaluation C ((jointEnlargeFamily J).test q) :=
  jointTailEvals J

/-- The enlarged record: transported bounds on the enlarged family with
the cleared backstep, retained request facts, uniform fields and composed
anchor agreement. Only the bounds field needs the pending metadata
transport; everything else is proved here.
Source: 03-separation.tex:91–112,1335–1374. -/
structure RootEnlargedFamily {D : PacketData C}
    {targets : PacketTargets C (D.plan (rootRequest D)).working}
    {S : RootAnchorSupply D targets} (J : RootJointFamily S) where
  B' : DifferentiatedPacketBounds (jointEnlargeFamily J) (jointEnlargeEvals J)
  rate_bound : ∀ q (i : Fin m) u,
    ((jointEnlargeFamily J).test q).geometry.commonStart < u →
    ((jointEnlargeFamily J).test q).path.referenceLog i u ≤
      J.rateConstant * ((jointEnlargeFamily J).test q).path.rate i u
  backstep_cleared :
    J.rateConstant * Real.log 4 +
      (J.Rq.withBackstep (jointTargetBackstep J)
        (jointTargetBackstep_le J)).safeIntervalLength + 1 ≤
      (J.Rq.withBackstep (jointTargetBackstep J)
        (jointTargetBackstep_le J)).backstep
  hlabel : ∀ sign, (sign, PacketLabel.root m) ∈
    (J.Rq.withBackstep (jointTargetBackstep J) (jointTargetBackstep_le J)).labels
  hzeroth : [] ∈ (J.Rq.withBackstep (jointTargetBackstep J)
    (jointTargetBackstep_le J)).derivatives
  hfirst : ∀ slot : ComplexDerivativeSlot (n + k),
    [slot] ∈ (J.Rq.withBackstep (jointTargetBackstep J) (jointTargetBackstep_le J)).derivatives
  hsideweight : leadingSideWeight F ≤ (J.Rq.withBackstep (jointTargetBackstep J)
    (jointTargetBackstep_le J)).minimumSideWeight
  hjetorder : 2 ≤ (J.Rq.withBackstep (jointTargetBackstep J)
    (jointTargetBackstep_le J)).jetOrder
  polylog_bound : ∀ q,
    ((jointEnlargeFamily J).test q).geometry.polylogPower ≤ J.polylogPower
  buffer_bound : ∀ q,
    ((jointEnlargeFamily J).test q).geometry.bufferPower ≤ J.bufferPower
  side_weight_bound : ∀ q,
    ((jointEnlargeFamily J).test q).geometry.sideWeight ≤ J.sideWeight
  epsilon_fixed : ∀ q j,
    ((jointEnlargeFamily J).test q).geometry.epsilon j = J.epsilon j
  anchor_eq : ∀ q, ((jointEnlargeFamily J).test q).workingAnchor =
    (S.tests.family.test (J.idx (q + jointTailCount J))).workingAnchor
  input_eq : ∀ q, ((jointEnlargeFamily J).test q).input =
    (S.tests.family.test (J.idx (q + jointTailCount J))).input
  lift_eq : ∀ q, ((jointEnlargeEvals J q).lift =
    (S.tests.evaluation (J.idx (q + jointTailCount J))).lift)
  anchor_room : ∀ q sign,
    ((((jointEnlargeFamily J).test q).workingAnchor : ℝ) : ℂ) ∈
      (((jointEnlargeFamily J).test q).geometry.room sign C.firstBand).domain
  target_room : ∀ q, (fun j => (targets.point (S.tests.subsequence
    (J.idx (jointTailShift J q))) (Fin.castAdd k j) : ℂ)) ∈
    (J.Rq.withBackstep (jointTargetBackstep J)
      (jointTargetBackstep_le J)).ordinary.smaller

/-- Assemble the enlarged record from transported bounds. -/
def rootEnlargedOfBounds {D : PacketData C}
    {targets : PacketTargets C (D.plan (rootRequest D)).working}
    {S : RootAnchorSupply D targets} (J : RootJointFamily S)
    (B' : DifferentiatedPacketBounds (jointEnlargeFamily J)
      (jointEnlargeEvals J)) : RootEnlargedFamily J where
  B' := B'
  rate_bound := by
    intro q i u hu
    have hpath : ((jointEnlargeFamily J).test q).path =
        (J.A.test (jointTailShift J q)).path :=
      (jointEnlarge_spec J q).1
    have hcommon : ((jointEnlargeFamily J).test q).geometry.commonStart =
        (J.A.test (jointTailShift J q)).geometry.commonStart :=
      jointEnlarge_commonStart_eq (jointEnlarge_spec J q).1
        (jointEnlarge_spec J q).2.2.2.2.2
    rw [hcommon] at hu
    rw [hpath]
    exact J.rate_bound (jointTailShift J q) i u hu
  backstep_cleared := J.backstep_gap
  hlabel := fun sign => by
    have : (J.Rq.withBackstep (jointTargetBackstep J)
        (jointTargetBackstep_le J)).labels = J.Rq.labels := rfl
    rw [this]
    exact J.hlabel sign
  hzeroth := by
    have : (J.Rq.withBackstep (jointTargetBackstep J)
        (jointTargetBackstep_le J)).derivatives = J.Rq.derivatives := rfl
    rw [this]
    exact J.hzeroth
  hfirst := fun slot => by
    have : (J.Rq.withBackstep (jointTargetBackstep J)
        (jointTargetBackstep_le J)).derivatives = J.Rq.derivatives := rfl
    rw [this]
    exact J.hfirst slot
  hsideweight := by
    have : (J.Rq.withBackstep (jointTargetBackstep J)
        (jointTargetBackstep_le J)).minimumSideWeight = J.Rq.minimumSideWeight := rfl
    rw [this]
    exact J.hsideweight
  hjetorder := by
    have : (J.Rq.withBackstep (jointTargetBackstep J)
        (jointTargetBackstep_le J)).jetOrder = J.Rq.jetOrder := rfl
    rw [this]
    exact J.hjetorder
  polylog_bound := fun q => by
    have htest : (jointEnlargeFamily J).test q = jointEnlargeTests J q := rfl
    rw [htest, jointEnlarge_polylog_eq J q (jointEnlarge_spec J q).1
      (jointEnlarge_spec J q).2.2.2.2.2]
    exact J.polylog_bound (jointTailShift J q)
  buffer_bound := fun q => by
    have htest : (jointEnlargeFamily J).test q = jointEnlargeTests J q := rfl
    rw [htest, jointEnlarge_buffer_eq J q (jointEnlarge_spec J q).1
      (jointEnlarge_spec J q).2.2.2.2.2]
    exact J.buffer_bound (jointTailShift J q)
  side_weight_bound := fun q => by
    have htest : (jointEnlargeFamily J).test q = jointEnlargeTests J q := rfl
    rw [htest, jointEnlarge_sideWeight_eq J q (jointEnlarge_spec J q).1
      (jointEnlarge_spec J q).2.2.2.2.2]
    exact J.side_weight_bound (jointTailShift J q)
  epsilon_fixed := fun q j => by
    have htest : (jointEnlargeFamily J).test q = jointEnlargeTests J q := rfl
    rw [htest, jointEnlarge_epsilon_eq J q (jointEnlarge_spec J q).1
      (jointEnlarge_spec J q).2.2.2.2.2 j]
    exact J.epsilon_fixed (jointTailShift J q) j
  anchor_eq := fun q => by
    have h1 : ((jointEnlargeFamily J).test q).workingAnchor =
        (jointEnlargeTests J q).workingAnchor := rfl
    rw [h1, (jointEnlarge_spec J q).2.1, J.anchor_eq]
    rfl
  input_eq := fun q => by
    have h1 : ((jointEnlargeFamily J).test q).input =
        (jointEnlargeTests J q).input := rfl
    rw [h1, jointEnlarge_input_eq J q, J.input_eq]
    rfl
  lift_eq := fun q => by
    have h1 : (jointEnlargeEvals J q).lift =
        (J.E (jointTailShift J q)).lift := rfl
    rw [h1, J.lift_eq]
    rfl
  anchor_room := by
    intro q sign
    have htest : (jointEnlargeFamily J).test q = jointEnlargeTests J q := rfl
    have hroom := congrArg BandRoom.domain
      (geometry_room_eq (jointEnlarge_spec J q).1
        (jointEnlarge_spec J q).2.2.2.2.2 sign C.firstBand)
    have hmem := J.anchor_room (jointTailShift J q) sign
    have hanchor : (((jointEnlargeTests J q).workingAnchor : ℝ)) =
        ((J.A.test (jointTailShift J q)).workingAnchor : ℝ) := by
      rw [(jointEnlarge_spec J q).2.1]
    rw [htest, hroom, hanchor]
    exact hmem
  target_room := by
    intro q
    have hrr : (J.Rq.withBackstep (jointTargetBackstep J)
        (jointTargetBackstep_le J)).ordinary.smaller =
        J.Rq.ordinary.smaller := rfl
    rw [hrr]
    exact J.target_room (jointTailShift J q)

/-- Raised uniform data on the enlarged family. -/
def rootEnlargedRaised {D : PacketData C}
    {targets : PacketTargets C (D.plan (rootRequest D)).working}
    {S : RootAnchorSupply D targets} {J : RootJointFamily S}
    (En : RootEnlargedFamily J) :
    Σ' (B' : DifferentiatedPacketBounds (jointEnlargeFamily J)
      (jointEnlargeEvals J)),
      FirstBandUniformData (jointEnlargeFamily J) (jointEnlargeEvals J) B' :=
  jointRaisedUniform (jointEnlargeFamily J) (jointEnlargeEvals J) En.B'
    J.polylogPower En.polylog_bound J.bufferPower En.buffer_bound
    J.sideWeight En.side_weight_bound J.epsilon J.epsilon_positive
    En.epsilon_fixed En.hlabel En.hzeroth En.hfirst En.hsideweight
    En.hjetorder

end Hilbert16.RootTargets
