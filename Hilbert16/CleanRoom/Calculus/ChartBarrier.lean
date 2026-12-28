import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BackgroundJetComparison
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ServedBackgrounds
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.CleanRoom.Calculus.TrialPointReads
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.ExactZeroCharts.PacketRequestWitness
import Hilbert16.RequestRooms.AngularRooms
/-! # The logarithms of a served chart at the targets of trials

At the points of far trials the logarithms of the chart are those of the served test, whose real backgrounds
have the jets of the reference. So a point below the side of a band of the reference lies inside the side
contour of the chart, for every smaller side weight and larger side power.
Source: `02-flags.tex:581–634,659–697,729–774`; `03-separation.tex:36–54,114–147`; `04-calculus.tex:95–122,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.LocalElimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The side barrier of one band in terms of the logarithms of all scales.
Source: `02-flags.tex:597–634`; `03-separation.tex:36–54`. -/
def logBarrier (f : Fin m → ℂ) (j : Fin m) (weight power : ℝ) : ℂ :=
  Complex.exp (f j) - (weight : ℂ) * ∑ i ∈ Finset.univ.filter (j < ·), Complex.exp (f i) -
    Complex.exp (f j) / Complex.exp ((power : ℂ) * Complex.log (f j))

theorem barrier_eq_logBarrier {P : FreePath F} (D : BandDetermination P) (j : Fin m) (weight power : ℝ) (z : ℂ) :
    D.barrier j weight power z = logBarrier (fun l => D.logarithm l z) j weight power := rfl

/-- The logarithms of a chart at one determination lie inside the side contour of a band.
Source: `02-flags.tex:597–634`; `03-separation.tex:36–54,114–147`. -/
def InsideSide (C : PacketCore Tag F n b) (weight power : ℝ) (sign : Bool) (band : Fin m) (tag : Tag)
    (y : ComplexSpace (n + k)) : Prop :=
  ∃ f : ∀ l, RepresentativeAt (C.logarithm sign band l) tag y,
    0 < (f band).value.re ∧ 0 < (logBarrier (fun l => (f l).value) band weight power).re

/-- The side condition reads the logarithms of the chart only. -/
theorem InsideSide.of_logarithm {C D : PacketCore Tag F n b} {weight power : ℝ} {sign : Bool} {band : Fin m} {tag : Tag}
    {y : ComplexSpace (n + k)} (h : InsideSide C weight power sign band tag y) (same : D.logarithm = C.logarithm) :
    InsideSide D weight power sign band tag y := by
  unfold InsideSide
  rw [same]
  exact h

/-- The side condition is open. -/
theorem InsideSide.eventually {C : PacketCore Tag F n b} {weight power : ℝ} {sign : Bool} {band : Fin m} {tag : Tag}
    {y : ComplexSpace (n + k)} (h : InsideSide C weight power sign band tag y) :
    ∀ᶠ y' in 𝓝 y, InsideSide C weight power sign band tag y' := by
  obtain ⟨f, positive, inside⟩ := h
  have continuous (l : Fin m) : ContinuousAt ((C.logarithm sign band l).value (f l).representative) y :=
    ((C.logarithm sign band l).smooth (f l).representative).continuousOn.continuousAt
      (((C.logarithm sign band l).domain_open _).mem_nhds (f l).contains)
  have domains : ∀ᶠ y' in 𝓝 y, ∀ l, y' ∈ (C.logarithm sign band l).domain (f l).representative :=
    eventually_all.mpr fun l => ((C.logarithm sign band l).domain_open _).mem_nhds (f l).contains
  have slit : (C.logarithm sign band band).value (f band).representative y ∈ Complex.slitPlane := Or.inl positive
  have barrier : ContinuousAt (fun y' => (logBarrier (fun l => (C.logarithm sign band l).value (f l).representative y')
      band weight power).re) y := by
    refine Complex.continuous_re.continuousAt.comp ?_
    unfold logBarrier
    refine ((continuous band).cexp.sub (continuousAt_const.mul (tendsto_finsetSum _ fun l _ => (continuous l).cexp))).sub ?_
    refine (continuous band).cexp.div (continuousAt_const.mul ((continuous band).clog slit)).cexp (Complex.exp_ne_zero _)
  have real : ContinuousAt (fun y' => ((C.logarithm sign band band).value (f band).representative y').re) y :=
    Complex.continuous_re.continuousAt.comp (continuous band)
  filter_upwards [domains, real.eventually (lt_mem_nhds positive), barrier.eventually (lt_mem_nhds inside)] with y' h₁ h₂ h₃
  exact ⟨fun l => ⟨(f l).representative, h₁ l, (f l).same_lift⟩, h₂, h₃⟩

/-- The jets of the reference backgrounds of a served test are those of the family of its trial.
Source: `02-flags.tex:735–747`; `04-calculus.tex:795–803`. -/
theorem FrameServing.background_jets {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace n)}
    {order : ℕ} {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
    {A : ControlledPacketTests F b₁ R₁ ι} {X : FrameTrials C near order A} (S : FrameServing C mark power W X) (i : ι)
    (l : Fin m) {a : ℕ} (small : a ≤ order) :
    realJet a (fun t => ((S.actual.test i).path.referenceBackground t l : ℂ)) (X.point i).re =
      realJet a (fun t => ((A.test i).path.referenceBackground t l : ℂ)) (X.point i).re := by
  have past : (S.actual.test i).workingAnchor - W.backstep < (X.point i).re := by
    rw [← (S.actual.test i).geometry_backstep]
    exact S.before i
  have input (t : ℝ) : packetRealSourcePath (S.actual.test i) t =
      freePathInput (A.test i).path (X.tests.reference i) t := by
    funext j
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simp only [packetRealSourcePath, freePathInput, Fin.append_left, S.ordinary i, X.tests.test_reference]
    · simp only [packetRealSourcePath, freePathInput, Fin.append_right, S.free_log i]
  have germ : (fun t => ((S.actual.test i).path.referenceBackground t l : ℂ)) =ᶠ[𝓝 (X.point i).re]
      fun t => (C.realBackgroundFunction (freePathInput (A.test i).path (X.tests.reference i) t) l : ℂ) := by
    filter_upwards [Ioi_mem_nhds past] with t ht
    rw [(S.references i t ht).2, input t]
  rw [← X.background_jets i l a small]
  simp only [realJet, ← iteratedDeriv_eq_iterate]
  exact germ.iteratedDeriv_eq a

/-- The logarithms of a chart at the points of all trials with boxes in `room` served with a lead lie inside its side contour,
after the side weight, the join ceilings, the orders and the backstep of the family.
Source: `02-flags.tex:581–634,659–697`; `04-calculus.tex:95–122,795–855`. -/
def InsideSideIn (C : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ)
    (weight₀ power₀ outer : ℝ) (ceiling : Fin m → ℝ) (side lead : ℝ) (jets : ℕ) (backstep : ℝ)
    (room : Set (ComplexSpace n)) : Prop :=
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ ceiling j) → jets ≤ R₁.jetOrder →
        jets ≤ R₁.taylorOrder → R₁.backstep < backstep → A.InAngularRooms →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
        ∀ {near : Set (ComplexSpace n)} (X : FrameTrials C near order A), X.box ⊆ room →
          ∃ far : RateThreshold m, CommonFar A far ∧
            ∀ i, X.ServedWith far lead i →
              weight₀ ≤ (A.test i).geometry.sideWeight → (A.test i).geometry.sidePower ≤ outer →
              InsideSide C weight₀ power₀ (X.sign i) (X.band i) (mark (A.test i).path.freeLog (X.sign i) (X.band i))
                (X.input i)

/-- The request at which a chart is read inside its sides: given join ceilings, a backstep beyond a given one and a
Taylor order of at least seven. -/
def sideRequest (β : ℝ) {ceiling : Fin m → ℝ} (ceiling0 : ∀ j, 0 < ceiling j) : PacketRequest m n k b :=
  { (ExactZeroCharts.packet_request_nonempty m n k b).some with
    maximumJoinEpsilon := ceiling
    maximumJoinEpsilon_positive := ceiling0
    taylorOrder := max (ExactZeroCharts.packet_request_nonempty m n k b).some.taylorOrder 7
    backstep := max (ExactZeroCharts.packet_request_nonempty m n k b).some.backstep (β + 1)
    backstep_positive := (ExactZeroCharts.packet_request_nonempty m n k b).some.backstep_positive.trans_le
      (le_max_left _ _) }

/-- One bound of the orders of all side requests. -/
def sideOrder (m n k : ℕ) (b : Space n) : ℕ :=
  max (ExactZeroCharts.packet_request_nonempty m n k b).some.jetOrder
    (max (ExactZeroCharts.packet_request_nonempty m n k b).some.taylorOrder 7)

theorem sideRequest_jetOrder (β : ℝ) {ceiling : Fin m → ℝ} (ceiling0 : ∀ j, 0 < ceiling j) :
    (sideRequest (n := n) (k := k) (b := b) β ceiling0).jetOrder ≤ sideOrder m n k b :=
  le_max_left _ _

theorem sideRequest_taylorOrder (β : ℝ) {ceiling : Fin m → ℝ} (ceiling0 : ∀ j, 0 < ceiling j) :
    (sideRequest (n := n) (k := k) (b := b) β ceiling0).taylorOrder ≤ sideOrder m n k b :=
  le_max_right _ _

/-- A chart which serves one request of Taylor order at least seven in one neighbourhood, at a side weight and a lead,
keeps the trials of that neighbourhood served with the lead inside its sides, below the join angles and the backstep of
the request. Source: `02-flags.tex:581–634,659–697`; `04-calculus.tex:36–77,95–122,795–855`. -/
theorem JointGrowth.ServesRequestAt.insideSide {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} {near₀ : Set (ComplexSpace n)} {jets : ℕ} {W : PacketRequest m n k b} {side lead : ℝ}
    (depth : 7 ≤ W.taylorOrder) (deep : 7 ≤ order) {weight₀ power₀ outer : ℝ}
    (weight0 : 0 ≤ weight₀) (strict : outer < power₀) (top : power₀ ≤ 4) (low : 2 ≤ power₀)
    (families : JointGrowth.ServesRequestAt C mark order power near₀ jets W side lead) :
    InsideSideIn C mark order power weight₀ power₀ outer W.maximumJoinEpsilon side lead (max jets 7) W.backstep
      (W.ordinary.larger ∩ near₀) := by
  classical
  intro n₁ b₁ R₁ ι A weight joins jet taylor back angular tuned inner less powers near X fit₁
  have fit : X.box ⊆ W.ordinary.larger := fit₁.trans inter_subset_left
  have depth₁ : 7 ≤ R₁.taylorOrder := (le_max_right _ _).trans taylor
  obtain ⟨first, commonFirst, admits⟩ := families A weight joins ((le_max_left _ _).trans jet)
    ((le_max_left _ _).trans taylor) back angular tuned inner less powers X (fit₁.trans inter_subset_right) fit
  let κ := {i // X.ServedWith first lead i}
  obtain ⟨S⟩ := admits κ Subtype.val fun a => a.property
  let L : ℝ := loweredBound W.taylorOrder S.actual.commonBound 2 + loweredBound R₁.taylorOrder A.commonBound 2
  have L0 : 0 ≤ L := (add_pos (loweredBound_positive two_pos S.actual.commonBound_positive)
    (loweredBound_positive two_pos A.commonBound_positive)).le
  obtain ⟨own, commonOwn, reads⟩ := controlledFamily_trialOwn_at A L0 weight0 strict top low
  obtain ⟨late, commonLate, floors⟩ := controlledFamily_lateFloors A 3 (show (0 : ℝ) < 1 / 100 by norm_num)
  refine ⟨⟨first.comparisons ++ (own.comparisons ++ late.comparisons)⟩,
    commonFirst.append (commonOwn.append commonLate), fun i ready weightLe powerLe => ?_⟩
  have here : X.ServedWith first lead i := ready.weaken fun e he => List.mem_append_left _ he
  have readyOwn : own.Ready (A.test i).path (X.point i).re := fun e he =>
    ready.ready e (List.mem_append_right _ (List.mem_append_left _ he))
  have readyLate : late.Ready (A.test i).path (X.point i).re := fun e he =>
    ready.ready e (List.mem_append_right _ (List.mem_append_right _ he))
  let a : κ := ⟨i, here⟩
  let T := S.actual.test a
  let z := X.point i
  let sign := X.sign i
  let j := X.band i
  have inside : z ∈ (T.geometry.room sign j).domain := (S.usable a).1
  have old := (X.usable i).1
  have past : (A.test i).path.start < z.re :=
    (A.test i).path_backstep.trans_lt ((A.test i).cut_lt_re_of_mem_room old)
  obtain ⟨error, nodes, _⟩ := floors i z.re past readyLate
  have thin : |z.im| < 1 := by
    have h := AngularGeometry.room_height_le (A.test i).geometry old
      ((A.geometry_error_le_of_mem_room old).trans error)
    refine h.trans_lt ?_
    rw [div_lt_one (by linarith [(nodes j).2])]
    linarith [(nodes j).2]
  have close (l : Fin m) : ‖(T.geometry.determination sign j).background z l -
      ((A.test i).geometry.determination sign j).background z l‖ ≤ L * |z.im| ^ 8 := by
    obtain ⟨B, bd, bv, br, bc⟩ := ControlledBackground.lower (S.actual.backgroundControl a sign j l) depth two_pos
      (S.actual.background_bound a sign j l)
    obtain ⟨B', bd', bv', br', bc'⟩ := ControlledBackground.lower (A.backgroundControl i sign j l) depth₁ two_pos
      (A.background_bound i sign j l)
    have half : z ∈ {z : ℂ | |z.im| < 2 / 2} := by
      change |z.im| < 2 / 2
      rwa [div_self two_ne_zero]
    have inB : z ∈ B.domain := by
      rw [bd]
      exact ⟨S.actual.background_domain a sign j l ⟨inside, T.cut_le_re_of_mem_room inside⟩, half⟩
    have inB' : z ∈ B'.domain := by
      rw [bd']
      exact ⟨A.background_domain i sign j l ⟨old, (A.test i).cut_le_re_of_mem_room old⟩, half⟩
    have ref : (S.actual.backgroundControl a sign j l).reference = fun t => (T.path.referenceBackground t l : ℂ) :=
      funext (S.actual.background_reference a sign j l)
    have ref' : (A.backgroundControl i sign j l).reference = fun t => ((A.test i).path.referenceBackground t l : ℂ) :=
      funext (A.background_reference i sign j l)
    have h := controlledBackground_difference_le B B' inB inB' (fun r hr => by
      rw [br, ref, br', ref']
      exact S.background_jets a l (hr.trans deep))
    rw [bv, S.actual.background_value a sign j l inside, bv', A.background_value i sign j l old] at h
    exact h.trans (mul_le_mul_of_nonneg_right (add_le_add bc bc') (by positivity))
  obtain ⟨_, _, barrier, large⟩ := reads i sign j z (X.usable i) readyOwn weightLe powerLe T.path (T.geometry.determination sign j)
    (T.geometry.domain_inside sign j inside) (congrFun (S.free_log a) z) fun l _ => close l
  have place : T.input z = X.input i := S.input_point a
  have lifts : (S.seed a).lift = mark (A.test i).path.freeLog := S.lifts a
  have found (l : Fin m) : ∃ r : RepresentativeAt (C.logarithm sign j l) (mark (A.test i).path.freeLog sign j) (X.input i),
      r.value = (T.geometry.determination sign j).logarithm l z := by
    obtain ⟨V, r, openV, hz, tag, read⟩ := ((S.seed a).logarithm sign j l).locally_represented z inside
    obtain ⟨dom, jets⟩ := read z ⟨hz, inside⟩
    refine ⟨⟨r, place ▸ dom, tag.trans ((S.seed a).logarithm_lift sign j l |>.trans (congrFun (congrFun lifts sign) j))⟩, ?_⟩
    have h := (jets []).symm.trans ((S.seed a).logarithm_identity sign j l z inside)
    change (C.logarithm sign j l).value r (T.input z) = _ at h
    rw [place] at h
    exact h
  choose f value using found
  refine ⟨f, by rw [value]; exact one_pos.trans_le large, ?_⟩
  rw [show (fun l => (f l).value) = fun l => (T.geometry.determination sign j).logarithm l z from funext value]
  rw [barrier_eq_logBarrier] at barrier
  exact one_pos.trans_le barrier

/-- A chart which serves one side request in one neighbourhood keeps the trials of that neighbourhood inside its sides.
Source: `02-flags.tex:659–697`; `04-calculus.tex:36–77,795–855`. -/
theorem JointGrowth.ServesRequestIn.insideSide_at {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} {near₀ : Set (ComplexSpace n)} (deep : 7 ≤ order) {weight₀ power₀ outer : ℝ}
    (weight0 : 0 ≤ weight₀) (strict : outer < power₀) (top : power₀ ≤ 4) (low : 2 ≤ power₀) {β : ℝ}
    {ceiling : Fin m → ℝ} {ceiling0 : ∀ j, 0 < ceiling j} {jets : ℕ}
    (serve : JointGrowth.ServesRequestWith C mark order power near₀ jets (sideRequest β ceiling0)) :
    ∃ side lead : ℝ, 0 ≤ lead ∧
      InsideSideIn C mark order power weight₀ power₀ outer ceiling side lead (max jets 7) ((sideRequest (m := m) (n := n) (k := k) (b := b) β ceiling0).backstep)
        ((sideRequest (n := n) (k := k) (b := b) β ceiling0).ordinary.larger ∩ near₀) := by
  obtain ⟨side, lead, lead0, families⟩ := serve
  exact ⟨side, lead, lead0, JointGrowth.ServesRequestAt.insideSide (W := sideRequest β ceiling0) (le_max_right _ _) deep
    weight0 strict top low families⟩

/-- The logarithms of a served chart at the points of all trials served with a lead lie inside its side contour, when the side
weight of the family is larger and its side power smaller than those of the contour.
Source: `02-flags.tex:581–634,659–697,729–774`; `03-separation.tex:36–54,114–147`; `04-calculus.tex:95–122,795–855`. -/
theorem ServesFrame.insideSide {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} (serve : ServesFrame C mark order power) (deep : 7 ≤ order) {weight₀ power₀ outer : ℝ}
    (weight0 : 0 ≤ weight₀) (strict : outer < power₀) (top : power₀ ≤ 4) (low : 2 ≤ power₀) (β : ℝ)
    {ceiling : Fin m → ℝ} (ceiling0 : ∀ j, 0 < ceiling j) (capped : ∀ j, ceiling j ≤ serve.ceiling (sideOrder m n k b) j) :
    ∃ (side lead : ℝ) (jets : ℕ) (backstep : ℝ) (room : Set (ComplexSpace n)), β < backstep ∧ IsOpen room ∧
      complexify b ∈ room ∧ 0 ≤ lead ∧
      InsideSideIn C mark order power weight₀ power₀ outer ceiling side lead jets backstep room := by
  obtain ⟨near₀, jets₀, opened, inside, families⟩ := (serve.at (sideOrder m n k b) (sideRequest β ceiling0)
    (sideRequest_jetOrder β ceiling0) (sideRequest_taylorOrder β ceiling0) capped).startsWith
  obtain ⟨side, lead, lead0, reading⟩ :=
    JointGrowth.ServesRequestIn.insideSide_at deep weight0 strict top low (jets := jets₀) families.requestWith
  exact ⟨side, lead, max jets₀ 7, (sideRequest (m := m) (n := n) (k := k) (b := b) β ceiling0).backstep,
    (sideRequest (n := n) (k := k) (b := b) β ceiling0).ordinary.larger ∩ near₀, (lt_add_one β).trans_le (le_max_right _ _),
    (sideRequest (n := n) (k := k) (b := b) β ceiling0).ordinary.larger_open.inter opened,
    ⟨(sideRequest (n := n) (k := k) (b := b) β ceiling0).ordinary.closure_inside
      (subset_closure (sideRequest (n := n) (k := k) (b := b) β ceiling0).ordinary.contains_germ), inside⟩, lead0,
    reading⟩

/-- A chart which serves every request in one neighbourhood keeps the trials of one room inside its sides, for every
backstep and every join ceilings. Source: `02-flags.tex:659–697`; `04-calculus.tex:36–77,795–855`. -/
theorem JointGrowth.ServesRequestIn.roomInsideSide {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} {near₀ : Set (ComplexSpace n)}
    (serves : OrderJetCeilings (JointGrowth.ServesRequestWith C mark order power near₀))
    (deep : 7 ≤ order) {weight₀ power₀ outer : ℝ}
    (weight0 : 0 ≤ weight₀) (strict : outer < power₀) (top : power₀ ≤ 4) (low : 2 ≤ power₀) (β : ℝ)
    {ceiling : Fin m → ℝ} (ceiling0 : ∀ j, 0 < ceiling j)
    (capped : ∀ j, ceiling j ≤ serves.ceiling (sideOrder m n k b) j) :
    ∃ (side lead : ℝ) (backstep : ℝ), β < backstep ∧ 0 ≤ lead ∧
      InsideSideIn C mark order power weight₀ power₀ outer ceiling side lead (max (serves.jets (sideOrder m n k b)) 7)
        (backstep) ((ExactZeroCharts.packet_request_nonempty m n k b).some.ordinary.larger ∩ near₀) := by
  obtain ⟨side, lead, lead0, reading⟩ := JointGrowth.ServesRequestIn.insideSide_at deep weight0 strict top low
    (serves.at (sideOrder m n k b) (sideRequest β ceiling0) (sideRequest_jetOrder β ceiling0)
      (sideRequest_taylorOrder β ceiling0) capped)
  exact ⟨side, lead, _, (lt_add_one β).trans_le (le_max_right _ _), lead0, reading⟩

/-- Two side requests agree before the ceiling: they differ at most in the angles and the backstep. -/
theorem sideRequest_sameBeforeCeiling (β β' : ℝ) {ceiling ceiling' : Fin m → ℝ} (ceiling0 : ∀ j, 0 < ceiling j)
    (ceiling0' : ∀ j, 0 < ceiling' j) :
    (sideRequest (n := n) (k := k) (b := b) β ceiling0).SameBeforeCeiling (sideRequest β' ceiling0') :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The logarithms of a served chart lie inside its side contour at the points of all trials served with one lead,
fixed with a cap of the join ceilings before the ceilings and the backstep: the side requests below the cap form one
class, served with one lead, so for every backstep and every join ceilings below the cap a side weight, jets, a larger
backstep and an open room hold the trials of the room served with that lead inside the sides.
Source: `02-flags.tex:581–634,659–697,729–774`; `03-separation.tex:36–54,91–98,114–147,191–204`;
`04-calculus.tex:95–122,795–855`. -/
theorem ServesFrame.insideSideLed {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} (serve : ServesFrame C mark order power) (deep : 7 ≤ order) {weight₀ power₀ outer : ℝ}
    (weight0 : 0 ≤ weight₀) (strict : outer < power₀) (top : power₀ ≤ 4) (low : 2 ≤ power₀)
    {cap : Fin m → ℝ} (cap0 : ∀ j, 0 < cap j) (capped : ∀ j, cap j ≤ serve.ceiling (sideOrder m n k b) j) :
    ∃ lead : ℝ, 0 ≤ lead ∧ ∀ (β : ℝ) {ceiling : Fin m → ℝ} (ceiling0 : ∀ j, 0 < ceiling j), (∀ j, ceiling j ≤ cap j) →
      ∃ (side : ℝ) (jets : ℕ) (backstep : ℝ) (room : Set (ComplexSpace n)),
      β < backstep ∧ IsOpen room ∧ complexify b ∈ room ∧
      InsideSideIn C mark order power weight₀ power₀ outer ceiling side lead jets backstep room := by
  obtain ⟨lead, lead0, serveAt⟩ := serve.at (sideOrder m n k b) (sideRequest 0 cap0)
    (sideRequest_jetOrder 0 cap0) (sideRequest_taylorOrder 0 cap0) capped
  refine ⟨lead, lead0, fun β ceiling ceiling0 below => ?_⟩
  let W : PacketRequest m n k b := sideRequest β ceiling0
  obtain ⟨near, side, jets, opened, contains, families⟩ :=
    serveAt W (sideRequest_sameBeforeCeiling 0 β cap0 ceiling0) below
  have starts : JointGrowth.ServesStartsAt C mark order power near jets W side lead := families
  exact ⟨side, max jets 7, W.backstep, W.ordinary.larger ∩ near, (lt_add_one β).trans_le (le_max_right _ _),
    W.ordinary.larger_open.inter opened, ⟨W.ordinary.closure_inside (subset_closure W.ordinary.contains_germ), contains⟩,
    JointGrowth.ServesRequestAt.insideSide (W := W) (le_max_right _ _) deep weight0 strict top low starts.requestAt⟩

/-- A chart which serves every request in one neighbourhood with the starts of its trials and a lead fixed with the
class of the request keeps the trials of one room served with one lead inside its sides, fixed with a cap of the join
ceilings before the ceilings and the backstep: for every backstep and every join ceilings below the cap a side weight
and a larger backstep.
Source: `02-flags.tex:659–697`; `03-separation.tex:91–98,191–204`; `04-calculus.tex:36–77,795–855`. -/
theorem JointGrowth.ServesStartsLed.roomInsideSideLed {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} {near₀ : Set (ComplexSpace n)}
    (serves : OrderJetCeilings (JointGrowth.ServesStartsLed C mark order power near₀))
    (deep : 7 ≤ order) {weight₀ power₀ outer : ℝ}
    (weight0 : 0 ≤ weight₀) (strict : outer < power₀) (top : power₀ ≤ 4) (low : 2 ≤ power₀)
    {cap : Fin m → ℝ} (cap0 : ∀ j, 0 < cap j)
    (capped : ∀ j, cap j ≤ serves.ceiling (sideOrder m n k b) j) :
    ∃ lead : ℝ, 0 ≤ lead ∧ ∀ (β : ℝ) {ceiling : Fin m → ℝ} (ceiling0 : ∀ j, 0 < ceiling j), (∀ j, ceiling j ≤ cap j) →
      ∃ side backstep : ℝ, β < backstep ∧
      InsideSideIn C mark order power weight₀ power₀ outer ceiling side lead (max (serves.jets (sideOrder m n k b)) 7)
        backstep ((ExactZeroCharts.packet_request_nonempty m n k b).some.ordinary.larger ∩ near₀) := by
  obtain ⟨lead, lead0, serveAt⟩ := serves.at (sideOrder m n k b) (sideRequest 0 cap0)
    (sideRequest_jetOrder 0 cap0) (sideRequest_taylorOrder 0 cap0) capped
  refine ⟨lead, lead0, fun β ceiling ceiling0 below => ?_⟩
  obtain ⟨side, families⟩ := serveAt (sideRequest β ceiling0) (sideRequest_sameBeforeCeiling 0 β cap0 ceiling0) below
  exact ⟨side, (sideRequest (m := m) (n := n) (k := k) (b := b) β ceiling0).backstep,
    (lt_add_one β).trans_le (le_max_right _ _),
    JointGrowth.ServesRequestAt.insideSide (W := sideRequest β ceiling0) (le_max_right _ _) deep weight0 strict top low
      families.requestAt⟩

/-- A chart which serves one request on trials with jets to one order serves it on those with jets to a larger
order. -/
theorem ServesFrameAt.raise {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order order' : ℕ} {power : ℝ} {W : PacketRequest m n k b} (serve : ServesFrameAt C mark order power W)
    (le : order ≤ order') : ServesFrameAt C mark order' power W := by
  obtain ⟨lead, lead0, serveAt⟩ := serve
  refine ⟨lead, lead0, fun W' same below => ?_⟩
  obtain ⟨near, side, jets, opened, inside, families⟩ := serveAt W' same below
  refine ⟨near, side, jets, opened, inside, fun A weight joins jet taylor shorter angular tuned inner less powers near' X
    held fit => ?_⟩
  let X' : FrameTrials C near' order A := { X with background_jets := fun i l a ha => X.background_jets i l a (ha.trans le) }
  obtain ⟨far, common, admits⟩ := families A weight joins jet taylor shorter angular tuned inner less powers X' held fit
  refine ⟨far, common, fun κ index ready => ?_⟩
  obtain ⟨S, path, start⟩ := admits κ index ready
  exact ⟨{ S with }, path, start⟩

/-- A chart which serves trials with jets to one order serves those with jets to a larger order, below the same
ceiling. -/
theorem ServesFrame.raise {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order order' : ℕ} {power : ℝ} (serve : ServesFrame C mark order power) (le : order ≤ order') :
    ServesFrame C mark order' power :=
  fun T => ⟨serve.ceiling T, serve.ceiling_positive T, fun W jet taylor below => (serve.at T W jet taylor below).raise le⟩

/-- A chart which serves trials with jets to one order in one neighbourhood serves those with jets to a larger order
there. -/
theorem JointGrowth.ServesRequestIn.raise {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order order' : ℕ} {power : ℝ}
    {near₀ : Set (ComplexSpace n)} {W : PacketRequest m n k b}
    (serve : JointGrowth.ServesRequestIn C mark order power near₀ W) (le : order ≤ order') :
    JointGrowth.ServesRequestIn C mark order' power near₀ W := by
  obtain ⟨side, lead, jets, lead0, families⟩ := serve
  refine ⟨side, lead, jets, lead0, ?_⟩
  intro n₁ b₁ R₁ ι A weight joins jet taylor back angular tuned inner less powers near' X held fit
  let X' : FrameTrials C near' order A := { X with background_jets := fun i l a ha => X.background_jets i l a (ha.trans le) }
  obtain ⟨far, common, admits⟩ := families A weight joins jet taylor back angular tuned inner less powers X' held fit
  refine ⟨far, common, fun κ index ready => ?_⟩
  obtain ⟨S⟩ := admits κ index ready
  exact ⟨{ S with }⟩

/-- A chart which serves trials with jets to one order at a number of jets serves those with jets to a larger order
at the same number. -/
theorem JointGrowth.ServesRequestWith.raise {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order order' : ℕ}
    {power : ℝ} {near₀ : Set (ComplexSpace n)} {jets : ℕ} {W : PacketRequest m n k b}
    (serve : JointGrowth.ServesRequestWith C mark order power near₀ jets W) (le : order ≤ order') :
    JointGrowth.ServesRequestWith C mark order' power near₀ jets W := by
  obtain ⟨side, lead, lead0, families⟩ := serve
  refine ⟨side, lead, lead0, ?_⟩
  intro n₁ b₁ R₁ ι A weight joins jet taylor back angular tuned inner less powers near' X held fit
  let X' : FrameTrials C near' order A := { X with background_jets := fun i l a ha => X.background_jets i l a (ha.trans le) }
  obtain ⟨far, common, admits⟩ := families A weight joins jet taylor back angular tuned inner less powers X' held fit
  refine ⟨far, common, fun κ index ready => ?_⟩
  obtain ⟨S⟩ := admits κ index ready
  exact ⟨{ S with }⟩

/-- A chart which serves trials with jets to one order at a side weight and a lead serves those with jets to a larger
order at the same side weight and lead. -/
theorem JointGrowth.ServesRequestAt.raise {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order order' : ℕ}
    {power : ℝ} {near₀ : Set (ComplexSpace n)} {jets : ℕ} {W : PacketRequest m n k b} {side lead : ℝ}
    (serve : JointGrowth.ServesRequestAt C mark order power near₀ jets W side lead) (le : order ≤ order') :
    JointGrowth.ServesRequestAt C mark order' power near₀ jets W side lead := by
  intro n₁ b₁ R₁ ι A weight joins jet taylor back angular tuned inner less powers near' X held fit
  let X' : FrameTrials C near' order A := { X with background_jets := fun i l a ha => X.background_jets i l a (ha.trans le) }
  obtain ⟨far, common, admits⟩ := serve A weight joins jet taylor back angular tuned inner less powers X' held fit
  refine ⟨far, common, fun κ index ready => ?_⟩
  obtain ⟨S⟩ := admits κ index ready
  exact ⟨{ S with }⟩

#print axioms JointGrowth.ServesRequestWith.raise
#print axioms JointGrowth.ServesRequestAt.raise
#print axioms JointGrowth.ServesRequestAt.insideSide
#print axioms JointGrowth.ServesRequestIn.insideSide_at
#print axioms sideRequest_sameBeforeCeiling
#print axioms ServesFrame.insideSideLed
#print axioms JointGrowth.ServesStartsLed.roomInsideSideLed
#print axioms ServesFrame.insideSide
#print axioms JointGrowth.ServesRequestIn.roomInsideSide
#print axioms ServesFrameAt.raise
#print axioms ServesFrame.raise
#print axioms JointGrowth.ServesRequestIn.raise

end Hilbert16.CleanRoom
