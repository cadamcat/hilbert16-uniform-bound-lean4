import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.FrameMembers
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PassiveServed
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Ordinary
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.RequestRooms.AngularRooms
/-! # The served chart of an affine change

A served chart of a core over `b` gives a served chart of its affine change over `c`: the affine change of the chart,
with the marks, the order and the power of the old one. Trials of the new chart push to trials of the old chart: the
strip tests are carried by the affine change of the ordinary inputs, and they are read on half their strip. The old
chart serves the pushed trials at the pushed request. The rooms of an old serving lie in the ordinary domains of its
tests, which are the half strips, so they are thin for the new strip tests: every old member, with the new strip test
as its ordinary test, its flag evaluation pulled back along the affine change and its own backgrounds and constants,
is a member of a serving of the new chart (`FrameServing.exists_ofMembers`), once the rate and gap comparisons of the
reference family are added to the threshold. The own logarithm of a band, pulled back, grows with the old constant
times the norm of the linear part. The slow backgrounds pull back in the same way.
Source: `02-flags.tex:305–336,659–697`; `03-separation.tex:91–112`;
`04-calculus.tex:36–77,95–127,223–241,663–694,705–711,747–786,795–855,1089–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.AffineListed

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.PassiveLaw
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b c : Space n} (L : Space n ≃L[ℝ] Space n)

/-! ### The affine change of complex ordinary inputs -/

/-- The linear part of the affine change of complex packet inputs, over the reals. -/
abbrev affineInputLinear (k : ℕ) : ComplexSpace (n + k) →L[ℝ] ComplexSpace (n + k) :=
  (ordinaryBlockLinear k (complexOrdinaryLinear L.toContinuousLinearMap)).restrictScalars ℝ

/-- A bound of the linear part of the affine change of complex packet inputs, at least one. -/
def affineInputBound (k : ℕ) : ℝ := max 1 ‖affineInputLinear L k‖

theorem one_le_affineInputBound (k : ℕ) : 1 ≤ affineInputBound L k := le_max_left _ _

theorem norm_complexAffineOrdinary_le (z : ComplexSpace n) :
    ‖complexAffineOrdinary b c L z‖ ≤
      ‖(fun i => ((b - L c) i : ℂ))‖ + ‖complexOrdinaryLinear L.toContinuousLinearMap‖ * ‖z‖ := by
  unfold complexAffineOrdinary
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    ((complexOrdinaryLinear L.toContinuousLinearMap).le_opNorm z))

theorem hasFDerivAt_complexAffineOrdinary (z : ComplexSpace n) :
    HasFDerivAt (complexAffineOrdinary b c L) (complexOrdinaryLinear L.toContinuousLinearMap) z := by
  unfold complexAffineOrdinary
  exact (complexOrdinaryLinear L.toContinuousLinearMap).hasFDerivAt.const_add _

theorem hasFDerivAt_complexAffinePacketInput (x : ComplexSpace (n + k)) :
    HasFDerivAt (complexAffinePacketInput k b c L) (affineInputLinear L k) x := by
  unfold complexAffinePacketInput
  exact (affineInputLinear L k).hasFDerivAt.const_add _

theorem affinePacketInput_append (x : Space n) (f : Space k) :
    affinePacketInput k b c L (Fin.append x f) = Fin.append (affineOrdinaryMap b c L x) f := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [affinePacketInput_ordinary, Fin.append_left]
    congr 1
    funext l
    rw [Fin.append_left]
  · rw [affinePacketInput_free, Fin.append_right, Fin.append_right]

theorem freePathInput_affine (P : FreePath F) (x : ℝ → Space n) (t : ℝ) :
    affinePacketInput k b c L (freePathInput P x t) =
      freePathInput P (fun s => affineOrdinaryMap b c L (x s)) t :=
  affinePacketInput_append L _ _

/-- A first derivative which grows at the affine image of an input grows at the input, with the constant times the
bound of the linear part. -/
theorem growthAt_affine {h : ComplexSpace (n + k) → ℂ} {x : ComplexSpace (n + k)} {j : Fin m} {K f : ℝ}
    (hK : 0 ≤ K) (hf : 0 ≤ f) (g : GrowthAt F h (complexAffinePacketInput k b c L x) j K f) :
    GrowthAt F (h ∘ complexAffinePacketInput k b c L) x j (K * affineInputBound L k) f := by
  obtain ⟨hd, hzero, hbound⟩ := g
  have hD := hasFDerivAt_complexAffinePacketInput (b := b) (c := c) L x
  have hcomp : fderiv ℝ (h ∘ complexAffinePacketInput k b c L) x =
      (fderiv ℝ h (complexAffinePacketInput k b c L x)).comp (affineInputLinear L k) :=
    (hd.hasFDerivAt.comp x hD).fderiv
  have free : ∀ (v : ComplexSpace (n + k)) (l : Fin k), affineInputLinear L k v (Fin.natAdd n l) = v (Fin.natAdd n l) :=
    fun v l => ordinaryBlockLinear_right _ v l
  refine ⟨hd.comp x hD.differentiableAt, fun v hv hfree => ?_, fun v hfree => ?_⟩
  · rw [hcomp, ContinuousLinearMap.comp_apply]
    refine hzero (affineInputLinear L k v) (fun a => ?_) (fun l hl => by rw [free]; exact hfree l hl)
    change ordinaryBlockLinear k (complexOrdinaryLinear L.toContinuousLinearMap) v (Fin.castAdd k a) = 0
    rw [ordinaryBlockLinear_left]
    have : (fun j => v (Fin.castAdd k j)) = 0 := funext hv
    rw [this, map_zero]
    rfl
  · rw [hcomp, ContinuousLinearMap.comp_apply]
    have hv := hbound (affineInputLinear L k v) (fun l hl => by rw [free]; exact hfree l hl)
    have hM := one_le_affineInputBound L k
    have hnorm : ‖affineInputLinear L k v‖ ≤ affineInputBound L k * ‖v‖ :=
      ((affineInputLinear L k).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v))
    have hexp : Real.exp (K * f) ≤ Real.exp (K * affineInputBound L k * f) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hK hf])
    calc ‖fderiv ℝ h (complexAffinePacketInput k b c L x) (affineInputLinear L k v)‖
        ≤ K * Real.exp (K * f) * ‖affineInputLinear L k v‖ := hv
      _ ≤ K * Real.exp (K * f) * (affineInputBound L k * ‖v‖) :=
          mul_le_mul_of_nonneg_left hnorm (mul_nonneg hK (Real.exp_pos _).le)
      _ ≤ K * affineInputBound L k * Real.exp (K * affineInputBound L k * f) * ‖v‖ := by
          have := norm_nonneg v
          have hKM : 0 ≤ K * affineInputBound L k := mul_nonneg hK (by linarith)
          calc K * Real.exp (K * f) * (affineInputBound L k * ‖v‖)
              = K * affineInputBound L k * Real.exp (K * f) * ‖v‖ := by ring
            _ ≤ K * affineInputBound L k * Real.exp (K * affineInputBound L k * f) * ‖v‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hKM) (norm_nonneg v)

/-! ### Strip tests carried to the old point -/

/-- The reference of a strip test is smooth at every real point. -/
theorem stripReference_smooth {ι : Type} (O : StripTests n c ι) (i : ι) (u : ℝ) :
    ∃ U : Set ℝ, IsOpen U ∧ u ∈ U ∧ ∀ l, ContDiffOn ℝ ⊤ (fun v => (O.reference i v l : ℂ)) U := by
  refine ⟨testRealDomain (O.test 0 i), testRealDomain_open _, ?_, fun l => ?_⟩
  · change (u : ℂ) ∈ (O.test 0 i).domain
    rw [O.test_domain]
    change |(u : ℂ).im| < O.width
    simpa using O.width_positive
  · have h := testReference_smooth (O.test 0 i) l
    rw [O.test_reference] at h
    exact h

/-- The positive real jets of the carried reference are combinations of the jets of the reference. -/
theorem realJet_stripAffine {ι : Type} (O : StripTests n c ι) (i : ι) (j : Fin n) {a : ℕ} (ha : 0 < a) (u : ℝ) :
    realJet a (fun v => (affineOrdinaryMap b c L (O.reference i v) j : ℂ)) u =
      ∑ l, ((L.symm.symm.toContinuousLinearMap (Pi.single l 1) j : ℝ) : ℂ) *
        realJet a (fun v => (O.reference i v l : ℂ)) u := by
  obtain ⟨U, hU, hu, hr⟩ := stripReference_smooth O i u
  exact realJet_affine_image hU hu hr (b - L c) L.symm.symm.toContinuousLinearMap j ha

/-- Strip tests of the new chart carried to the old point by the affine change and read on half their strip. -/
def _root_.Hilbert16.CleanRoom.StripTests.affineHalf {ι : Type} (O : StripTests n c ι) : StripTests n b ι where
  width := O.width / 2
  width_positive := half_pos O.width_positive
  value i z := complexAffineOrdinary b c L (O.value i z)
  reference i s := affineOrdinaryMap b c L (O.reference i s)
  start := O.start
  test N i := (affineOrdinaryTest c b L.symm (O.test N i)).onStrip (O.width / 2) (half_pos O.width_positive)
    (by
      change interpolationStrip (O.width / 2) ⊆ (O.test N i).domain
      rw [O.test_domain N i]
      exact interpolationStrip_half O.width_positive)
  test_value N i := by
    change (fun z => complexAffineOrdinary b c L.symm.symm ((O.test N i).value z)) = _
    rw [O.test_value N i]
    rfl
  test_reference N i := by
    change (fun u => affineOrdinaryMap b c L.symm.symm ((O.test N i).real_reference u)) = _
    rw [O.test_reference N i]
    rfl
  test_start N i := O.test_start N i
  test_domain _ _ := rfl
  test_width _ _ := rfl
  bound := ‖(fun i => ((b - L c) i : ℂ))‖ + (‖complexOrdinaryLinear L.toContinuousLinearMap‖ + 1) * O.bound
  bound_positive := by
    have := O.bound_positive
    have := norm_nonneg (complexOrdinaryLinear L.toContinuousLinearMap)
    positivity
  value_bound i z hz := by
    have hv := O.value_bound i z (interpolationStrip_half O.width_positive hz)
    have := norm_nonneg (complexOrdinaryLinear L.toContinuousLinearMap)
    refine (norm_complexAffineOrdinary_le L _).trans (add_le_add le_rfl ?_)
    nlinarith [norm_nonneg (O.value i z), O.bound_positive]
  slope_bound i z hz := by
    have hz' := interpolationStrip_half O.width_positive hz
    have hdom : z ∈ (O.test 0 i).domain := by
      rw [O.test_domain 0 i]
      exact hz'
    have hd : DifferentiableAt ℂ (O.value i) z := by
      rw [← O.test_value 0 i]
      exact ((O.test 0 i).holomorphic z hdom).differentiableAt
    have hcomp : HasDerivAt (complexAffineOrdinary b c L ∘ O.value i)
        (complexOrdinaryLinear L.toContinuousLinearMap (deriv (O.value i) z)) z :=
      (hasFDerivAt_complexAffineOrdinary L (O.value i z)).comp_hasDerivAt z hd.hasDerivAt
    change ‖deriv (complexAffineOrdinary b c L ∘ O.value i) z‖ ≤ _
    rw [hcomp.deriv]
    have hs := O.slope_bound i z hz'
    have := norm_nonneg (complexOrdinaryLinear L.toContinuousLinearMap)
    refine ((complexOrdinaryLinear L.toContinuousLinearMap).le_opNorm _).trans ?_
    have h0 := norm_nonneg (fun i => ((b - L c) i : ℂ))
    nlinarith [norm_nonneg (deriv (O.value i) z), O.bound_positive]
  jetBound a := ‖b - L.symm.symm c‖ + inverseBound L.symm * max (O.jetBound a) 0
  jet_bound i j a u := by
    have hK : (0 : ℝ) ≤ max (O.jetBound a) 0 := le_max_right _ _
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · change ‖((affineOrdinaryMap b c L.symm.symm (O.reference i u) j : ℝ) : ℂ)‖ ≤ _
      exact affine_reference_value_le c b L.symm _ j hK
        (fun l => (O.jet_bound i l 0 u).trans (le_max_left _ _))
    · rw [realJet_stripAffine L O i j hpos u]
      refine (sum_coeff_le L.symm j (fun l => (O.jet_bound i l a u).trans (le_max_left _ _)) hK).trans ?_
      have := norm_nonneg (b - L.symm.symm c)
      linarith

theorem _root_.Hilbert16.CleanRoom.StripTests.SlowAfter.affineHalf {ι : Type} {O : StripTests n c ι}
    {start : ι → ℝ} (h : O.SlowAfter start) : (O.affineHalf (b := b) L).SlowAfter start := by
  intro a positive
  obtain ⟨small, bound⟩ := h a positive
  refine ⟨scaleModulus small (inverseBound L.symm) (inverseBound_pos L.symm).le, fun i j u hu => ?_⟩
  change ‖realJet a (fun v => (affineOrdinaryMap b c L (O.reference i v) j : ℂ)) u‖ ≤ _
  rw [realJet_stripAffine L O i j positive u]
  exact sum_coeff_le L.symm j (fun l => bound i l u hu) (small.nonnegative u)

/-! ### Trials carried to the old chart -/

section Trials

variable {K : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
  {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι}

/-- Trials of the affine chart carried to trials of the old chart, on half their strip. -/
def _root_.Hilbert16.CleanRoom.FrameTrials.affineHalf (X : FrameTrials (affineCore b c L K) near order A) :
    FrameTrials K (complexAffineOrdinary b c L '' near) order A where
  tests := X.tests.affineHalf L
  box := complexAffineOrdinary b c L '' X.box
  box_compact := X.box_compact.image (complexAffineOrdinary_continuous b c L)
  box_near := image_mono X.box_near
  range i := fun _ hz => mem_image_of_mem _ (X.range i (interpolationStrip_half X.tests.width_positive hz))
  sign := X.sign
  band := X.band
  point := X.point
  usable := X.usable
  upward := X.upward
  start := X.start
  start_before := X.start_before
  start_after := X.start_after
  tests_started := X.tests_started
  slow := X.slow.affineHalf L
  real_room i t ht := by
    have h := X.real_room i t ht
    change affinePacketInput k b c L (freePathInput (A.test i).path (X.tests.reference i) t) ∈ K.realDomain at h
    rw [freePathInput_affine] at h
    exact h
  background_jets i l a ha := by
    have h := X.background_jets i l a ha
    have e : ∀ t, affinePacketInput k b c L (freePathInput (A.test i).path (X.tests.reference i) t) =
        freePathInput (A.test i).path ((X.tests.affineHalf L).reference i) t :=
      fun t => freePathInput_affine L _ _ t
    change realJet a (fun t => (K.realBackgroundFunction (affinePacketInput k b c L
      (freePathInput (A.test i).path (X.tests.reference i) t)) l : ℂ)) (X.point i).re = _ at h
    simp only [e] at h
    exact h

theorem _root_.Hilbert16.CleanRoom.FrameTrials.affineHalf_input
    (X : FrameTrials (affineCore b c L K) near order A) (i : ι) :
    complexAffinePacketInput k b c L (X.input i) = (X.affineHalf L).input i := by
  change complexAffinePacketInput k b c L
    (Fin.append (X.tests.value i (X.point i)) fun l => Complex.exp ((A.test i).path.freeLog (X.point i) l)) = _
  exact complexAffinePacketInput_append b c L _ _

variable {X : FrameTrials (affineCore b c L K) near order A}

/-- A trial which leads its start at the threshold with the rate and gap comparisons of the reference family added
leads it at the threshold, carried. -/
theorem leadsBy_affineHalf {far : RateThreshold m} {step : ℝ} {i : ι}
    (h : X.LeadsBy ⟨far.comparisons ++ (rateGapThreshold A).comparisons⟩ step i) :
    (X.affineHalf L).LeadsBy far step i := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, ready_append_left h2, ready_append_left h3, h4.affineHalf L, fun t ht => ?_⟩
  have h := h5 t ht
  change affinePacketInput k b c L (freePathInput (A.test i).path (X.tests.reference i) t) ∈ K.realDomain at h
  rw [freePathInput_affine] at h
  exact h

theorem servedWith_affineHalf {far : RateThreshold m} {lead : ℝ} {i : ι}
    (h : X.ServedWith ⟨far.comparisons ++ (rateGapThreshold A).comparisons⟩ lead i) :
    (X.affineHalf L).ServedWith far lead i := by
  obtain ⟨ready, early | ⟨step, longer, leads⟩⟩ := h
  · exact ⟨ready_append_left ready, Or.inl ⟨early.1, ready_append_left early.2.1, early.2.2⟩⟩
  · exact ⟨ready_append_left ready, Or.inr ⟨step, longer, leadsBy_affineHalf L leads⟩⟩

end Trials

/-! ### Members of a serving of the affine chart -/

section MemberTests

variable {K : PacketCore Tag F n b} {W : PacketRequest m n k c}

/-- A test of the pushed request with an ordinary test of the new chart over its own: its path, anchor and geometry,
with the new ordinary test. -/
def affineMemberTest (U : PacketTest F n b (pushRequest b c L W)) (T : OrdinaryTest n c W.jetOrder)
    (range : ∀ sign j z, z ∈ (U.geometry.room sign j).domain → z ∈ T.domain ∧ T.value z ∈ W.ordinary.larger)
    (start : T.start ≤ U.workingAnchor - W.backstep) : PacketTest F n c W where
  path := U.path
  ordinary := T
  workingAnchor := U.workingAnchor
  working_anchor_after_tuning := U.working_anchor_after_tuning
  geometry := U.geometry
  geometry_order := U.geometry_order
  side_weight_guard := U.side_weight_guard
  join_epsilon_guard := U.join_epsilon_guard
  full_ordinary_range sign j z hz _ := range sign j z hz
  backstep_room := start
  path_backstep := U.path_backstep
  geometry_backstep := U.geometry_backstep

variable {U : PacketTest F n b (pushRequest b c L W)} {T : OrdinaryTest n c W.jetOrder}
  {range : ∀ sign j z, z ∈ (U.geometry.room sign j).domain → z ∈ T.domain ∧ T.value z ∈ W.ordinary.larger}
  {start : T.start ≤ U.workingAnchor - W.backstep}

theorem affineMemberTest_input (value : ∀ z, complexAffineOrdinary b c L (T.value z) = U.ordinary.value z) (z : ℂ) :
    complexAffinePacketInput k b c L ((affineMemberTest L U T range start).input z) = U.input z := by
  change complexAffinePacketInput k b c L (Fin.append (T.value z) fun j => Complex.exp (U.path.freeLog z j)) =
    Fin.append (U.ordinary.value z) fun j => Complex.exp (U.path.freeLog z j)
  rw [complexAffinePacketInput_append, value z]

theorem affineMemberTest_source
    (reference : ∀ u, affineOrdinaryMap b c L (T.real_reference u) = U.ordinary.real_reference u) (t : ℝ) :
    affinePacketInput k b c L (packetRealSourcePath (affineMemberTest L U T range start) t) =
      packetRealSourcePath U t := by
  change affinePacketInput k b c L (Fin.append (T.real_reference t) fun j => (Complex.exp (U.path.freeLog t j)).re) =
    Fin.append (U.ordinary.real_reference t) fun j => (Complex.exp (U.path.freeLog t j)).re
  rw [affinePacketInput_append, reference t]

/-- The flag evaluation of the old chart along the old test, pulled back along the member test. -/
def affineFlagEvaluation (value : ∀ z, complexAffineOrdinary b c L (T.value z) = U.ordinary.value z)
    (E : PacketFlagEvaluation K U) :
    PacketFlagEvaluation (affineCore b c L K) (affineMemberTest L U T range start) where
  lift := E.lift
  root_lifts := E.root_lifts
  background sign j l := pullLifted b c L (affineMemberTest_input L value) (E.background sign j l)
  logarithm sign j l := pullLifted b c L (affineMemberTest_input L value) (E.logarithm sign j l)
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := by
    intro sign j l z hz
    change expandJet L (E.background sign j l).jet [] z = _
    rw [expandJet_nil]
    exact E.background_identity sign j l z hz
  logarithm_identity := by
    intro sign j l z hz
    change expandJet L (E.logarithm sign j l).jet [] z = _
    rw [expandJet_nil]
    exact E.logarithm_identity sign j l z hz
  cutoffDomain := E.cutoffDomain
  cutoff r := pullLifted b c L (affineMemberTest_input L value) (E.cutoff r)

end MemberTests

section Members

variable {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
  {W : PacketRequest m n k c} {near : Set (ComplexSpace n)} {order n₁ : ℕ}
  {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι κ : Type} {A : ControlledPacketTests F b₁ R₁ ι}
  {X : FrameTrials (affineCore b c L K) near order A} {index : κ → ι}

/-- The rooms of an old serving of the carried trials lie in the half strips. -/
theorem affine_room_half (S : FrameServing K mark power (pushRequest b c L W) ((X.affineHalf L).reindex index))
    (a : κ) {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ ((S.actual.test a).geometry.room sign j).domain) :
    z ∈ interpolationStrip (X.tests.width / 2) := by
  have h := ((S.actual.test a).full_ordinary_range sign j z hz ((S.actual.test a).cut_lt_re_of_mem_room hz).le).1
  rw [S.ordinary a] at h
  exact h

theorem affine_room_range (S : FrameServing K mark power (pushRequest b c L W) ((X.affineHalf L).reindex index))
    (hlarger : X.box ⊆ W.ordinary.larger) (a : κ) :
    ∀ sign j z, z ∈ ((S.actual.test a).geometry.room sign j).domain →
      z ∈ (X.tests.test W.jetOrder (index a)).domain ∧
        (X.tests.test W.jetOrder (index a)).value z ∈ W.ordinary.larger := by
  intro sign j z hz
  have hz' : z ∈ interpolationStrip X.tests.width :=
    interpolationStrip_half X.tests.width_positive (affine_room_half L S a hz)
  refine ⟨?_, ?_⟩
  · rw [X.tests.test_domain]
    exact hz'
  · rw [X.tests.test_value]
    exact hlarger (X.range (index a) hz')

theorem affine_room_start (S : FrameServing K mark power (pushRequest b c L W) ((X.affineHalf L).reindex index))
    (a : κ) : (X.tests.test W.jetOrder (index a)).start ≤ (S.actual.test a).workingAnchor - W.backstep := by
  rw [X.tests.test_start]
  exact (X.tests_started (index a)).trans ((S.started a).trans_eq (S.actual.test a).geometry_backstep)

theorem affine_room_value (S : FrameServing K mark power (pushRequest b c L W) ((X.affineHalf L).reindex index))
    (a : κ) (z : ℂ) :
    complexAffineOrdinary b c L ((X.tests.test W.jetOrder (index a)).value z) =
      (S.actual.test a).ordinary.value z :=
  (congrArg (fun T => OrdinaryTest.value T z) (S.ordinary a)).symm

theorem affine_room_reference
    (S : FrameServing K mark power (pushRequest b c L W) ((X.affineHalf L).reindex index)) (a : κ) (u : ℝ) :
    affineOrdinaryMap b c L ((X.tests.test W.jetOrder (index a)).real_reference u) =
      (S.actual.test a).ordinary.real_reference u :=
  (congrArg (fun T => OrdinaryTest.real_reference T u) (S.ordinary a)).symm

/-- A member of a serving of the affine chart at a selected trial, from the member of an old serving of the carried
trials: its path, geometry, backgrounds and constants, with the new strip test. -/
def affineMember (S : FrameServing K mark power (pushRequest b c L W) ((X.affineHalf L).reindex index))
    (hlarger : X.box ⊆ W.ordinary.larger) {p : AngularParameters m}
    (hp : ∀ a, (S.actual.test a).InAngularRoomsAt p) (a : κ) :
    FrameMember (affineCore b c L K) mark power W X (index a) p.side S.actual.commonBound S.actual.commonBound
      S.actual.polylogBound S.actual.geometry_error where
  test := affineMemberTest L (S.actual.test a) (X.tests.test W.jetOrder (index a)) (affine_room_range L S hlarger a)
    (affine_room_start L S a)
  evaluation := affineFlagEvaluation L (affine_room_value L S a) (S.seed a)
  background := S.actual.backgroundControl a
  ordinary := rfl
  free_log := S.free_log a
  anchor := S.anchor a
  rules := S.actual.free_rules a
  marks := S.marks a
  real := S.free_reference a
  started := S.started a
  before := S.before a
  values l := ⟨S.logarithm_eq a l, S.rate_eq a l⟩
  usable := S.usable a
  clear := S.clear a
  constant_le := S.actual.geometry_bound a
  power_le := S.actual.polylog_bound a
  buffer_le := S.buffers a
  error_le := S.actual.geometry_error_bound a
  side_power := S.side_power a
  epsilon_eq := S.joins a
  angular := ⟨fun j => congrFun (S.joins a) j, (hp a).2.1, (hp a).2.2.1, (hp a).2.2.2.1, (hp a).2.2.2.2⟩
  thin _ _ _ hz := affine_room_half L S a hz
  controls sign j l := ⟨S.actual.background_bound a sign j l, S.actual.background_reference a sign j l,
    fun z hz => ⟨S.actual.background_domain a sign j l ⟨hz, ((S.actual.test a).cut_lt_re_of_mem_room hz).le⟩,
      S.actual.background_value a sign j l hz⟩⟩
  references t ht := by
    have hs := affineMemberTest_source L (range := affine_room_range L S hlarger a)
      (start := affine_room_start L S a) (affine_room_reference L S a) t
    obtain ⟨h1, h2⟩ := S.references a t ht
    refine ⟨?_, ?_⟩
    · show affinePacketInput k b c L _ ∈ K.realDomain
      rw [hs]
      exact h1
    · show _ = K.realBackgroundFunction (affinePacketInput k b c L _)
      rw [hs]
      exact h2
  lift := S.lifts a
  real_lift sign t ht := by
    have hs := affineMemberTest_source L (range := affine_room_range L S hlarger a)
      (start := affine_room_start L S a) (affine_room_reference L S a) t
    show _ = K.realLift (affinePacketInput k b c L _)
    rw [hs]
    exact S.real_lift a sign t ht

/-- The own logarithm of the band of an affine trial grows at its input with the constant of the old serving times
the bound of the linear part. -/
theorem affine_grows (S : FrameServing K mark power (pushRequest b c L W) ((X.affineHalf L).reindex index)) (a : κ)
    (ρ : RepresentativeAt ((affineCore b c L K).logarithm (X.sign (index a)) (X.band (index a)) (X.band (index a)))
      (mark (A.test (index a)).path.freeLog (X.sign (index a)) (X.band (index a))) (X.input (index a))) :
    GrowthAt F (((affineCore b c L K).logarithm (X.sign (index a)) (X.band (index a)) (X.band (index a))).value
      ρ.representative) (X.input (index a)) (X.band (index a)) (S.growth * affineInputBound L k)
      ((A.test (index a)).path.referenceLog (X.band (index a)) (X.point (index a)).re) := by
  have e : ((X.affineHalf L).reindex index).input a = complexAffinePacketInput k b c L (X.input (index a)) :=
    (X.affineHalf_input L (index a)).symm
  have g : GrowthAt F ((K.logarithm (X.sign (index a)) (X.band (index a)) (X.band (index a))).value
      ρ.representative) (((X.affineHalf L).reindex index).input a) (X.band (index a)) S.growth
      ((A.test (index a)).path.referenceLog (X.band (index a)) (X.point (index a)).re) :=
    S.grows a ⟨ρ.representative, by rw [e]; exact ρ.contains, ρ.same_lift⟩
  rw [e] at g
  have hf : 0 ≤ (A.test (index a)).path.referenceLog (X.band (index a)) (X.point (index a)).re :=
    (lt_trans zero_lt_one ((A.test (index a)).geometry.reference_positive (X.sign (index a)) (X.band (index a))
      (X.band (index a)) _ (X.usable (index a)).1.1)).le
  exact growthAt_affine L S.growth_pos.le hf g

end Members

/-! ### The service of the frame on the affine chart -/

variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}

theorem servesTrialsAt_affine {K : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {jets : ℕ}
    {W : PacketRequest m n k c} {side lead : ℝ}
    (h : ServesTrialsAt K mark order power near jets (pushRequest b c L W) side lead) :
    ServesTrialsAt (affineCore b c L K) mark order power (complexAffineOrdinary b c L ⁻¹' near) jets W side lead := by
  intro n₁ b₁ R₁ ι A hside hjoin hjet htaylor hback hrooms hexplicit inner hinner hpower near' X hnear hlarger
  obtain ⟨far, hfar, hserve⟩ := h A hside hjoin hjet htaylor hback hrooms hexplicit inner hinner hpower
    (X.affineHalf L) (by rintro _ ⟨y, hy, rfl⟩; exact hnear hy)
    (by
      rintro _ ⟨y, hy, rfl⟩
      change complexAffineOrdinary c b L.symm (complexAffineOrdinary b c L y) ∈ W.ordinary.larger
      rw [complexAffineOrdinary_left_inv]
      exact hlarger hy)
  refine ⟨⟨far.comparisons ++ (rateGapThreshold A).comparisons⟩, fun e he => ?_, fun κ index hserved => ?_⟩
  · rcases List.mem_append.mp he with he | he
    · exact hfar e he
    · exact (rateGapThreshold_shape A he).1
  obtain ⟨S, hstart, hlead⟩ := hserve κ index (fun a => servedWith_affineHalf L (far := far) (hserved a))
  obtain ⟨p, hside', hp⟩ := S.angular
  obtain ⟨Sv, hSv⟩ := FrameServing.exists_ofMembers X index hside' S.actual.commonBound_positive
    (affineMember L S hlarger hp) (fun a => ready_append_right (hserved a).1) (S.growth * affineInputBound L k)
    (mul_pos S.growth_pos (lt_of_lt_of_le zero_lt_one (one_le_affineInputBound L k)))
    (fun a ρ => affine_grows L S a ρ)
  refine ⟨Sv, fun a => ?_, fun step hs a hl => ?_⟩
  · rw [hSv a]
    exact hstart a
  · rw [hSv a]
    exact hlead step hs a (leadsBy_affineHalf L (far := far) hl)

theorem pushRequest_withBackstep (W : PacketRequest m n k c) (back : ℝ) (longer : W.backstep ≤ back) :
    pushRequest b c L (W.withBackstep back longer) = (pushRequest b c L W).withBackstep back longer := rfl

theorem complexify_affine_mem {near : Set (ComplexSpace n)} (h : Hilbert16.Blueprint.complexify b ∈ near) :
    Hilbert16.Blueprint.complexify c ∈ complexAffineOrdinary b c L ⁻¹' near := by
  change complexAffineOrdinary b c L (fun j => (c j : ℂ)) ∈ near
  rw [complexAffineOrdinary_base]
  exact h

theorem sameBeforeCeiling_push {R R' : PacketRequest m n k c} (h : R.SameBeforeCeiling R') :
    (pushRequest b c L R).SameBeforeCeiling (pushRequest b c L R') :=
  ⟨h.labels, h.retainedJoins, h.domainUses, congrArg (pushWords L) h.derivatives, h.transitions, h.normalizations,
    h.jetOrder, h.taylorOrder, h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant,
    congrArg (affineRoom c b L.symm) h.ordinary,
    congrArg (List.map (complexAffineOrdinary c b L.symm ⁻¹' ·)) h.ordinaryDomainRequirements⟩

theorem servesFrameAt_affine {K : PacketCore Tag F n b} {W : PacketRequest m n k c}
    (h : ServesFrameAt K mark order power (pushRequest b c L W)) :
    ServesFrameAt (affineCore b c L K) mark order power W := by
  obtain ⟨lead, hlead, hall⟩ := h
  refine ⟨lead, hlead, fun W' same below => ?_⟩
  obtain ⟨near, side, jets, hopen, hb, hs⟩ := hall (pushRequest b c L W') (sameBeforeCeiling_push L same) below
  exact ⟨complexAffineOrdinary b c L ⁻¹' near, side, jets,
    hopen.preimage (complexAffineOrdinary_continuous b c L), complexify_affine_mem L hb,
    servesTrialsAt_affine L (W := W') hs⟩

theorem servesFrame_affine {K : PacketCore Tag F n b} (h : ServesFrame K mark order power) :
    ServesFrame (affineCore b c L K) mark order power := by
  intro T
  obtain ⟨ceiling, positive, all⟩ := h T
  exact ⟨ceiling, positive, fun W jet taylor below =>
    servesFrameAt_affine L (all (pushRequest b c L W) jet taylor below)⟩

theorem firstMarks_affine {K : PacketCore Tag F n b} (h : FirstMarks K mark) :
    FirstMarks (affineCore b c L K) mark :=
  fun φ sign x hx => h φ sign (affinePacketInput k b c L x) hx

theorem chartFrameServed_affine {K : PacketCore Tag F n b} (h : ChartFrameServed K) :
    ChartFrameServed (affineCore b c L K) := by
  obtain ⟨mark, order, power, room, serves, first⟩ := h
  exact ⟨mark, order, power, room, (fun p low high => servesFrame_affine L (serves p low high)), firstMarks_affine L first⟩

/-! ### Slow backgrounds and the served chart -/

theorem realNeighbourhood_affine {K : PacketCore Tag F n b} {near : Set (ComplexSpace n)}
    (h : RealNeighbourhood K near) :
    RealNeighbourhood (affineCore b c L K) (complexAffineOrdinary b c L ⁻¹' near) where
  opened := h.opened.preimage (complexAffineOrdinary_continuous b c L)
  contains := complexify_affine_mem L h.contains
  real x hx := by
    have hx' : Hilbert16.Blueprint.complexify (affineOrdinaryMap b c L x) ∈ near := by
      have e := complexAffineOrdinary_real b c L x
      change complexAffineOrdinary b c L (fun j => (x j : ℂ)) ∈ near at hx
      rw [e] at hx
      exact hx
    exact h.real _ hx'

theorem slowBackgrounds_affine {K : PacketCore Tag F n b} (h : SlowBackgrounds K) :
    SlowBackgrounds (affineCore b c L K) := by
  intro J
  obtain ⟨near, jets, hnear, hall⟩ := h J
  refine ⟨complexAffineOrdinary b c L ⁻¹' near, jets, realNeighbourhood_affine L hnear, ?_⟩
  intro n₁ b₁ R₁ ι A hj ht htuned O box hbox hsub hrange hslow
  obtain ⟨M, H, hM, hfar, hbound⟩ := hall A hj ht htuned (O.affineHalf L) (complexAffineOrdinary b c L '' box)
    (hbox.image (complexAffineOrdinary_continuous b c L)) (by rintro _ ⟨y, hy, rfl⟩; exact hsub hy)
    (fun i z hz => mem_image_of_mem _ (hrange i (interpolationStrip_half O.width_positive hz))) (hslow.affineHalf L)
  refine ⟨M, H, hM, hfar, fun i lower t hlt hcut hstart hray hready l a ha => ?_⟩
  have hb := hbound i lower t hlt hcut hstart hray hready l a ha
  have e : (fun s : ℝ => K.realBackgroundFunction
      (freePathInput (A.test i).path ((O.affineHalf (b := b) L).reference i) s) l) =
      fun s => (affineCore b c L K).realBackgroundFunction (freePathInput (A.test i).path (O.reference i) s) l := by
    funext s
    exact congrArg (fun x => K.realBackgroundFunction x l) (freePathInput_affine L _ _ s).symm
  rw [e] at hb
  exact hb

/-- The served chart of an affine change: the affine change of the chart, with the marks, the order and the power of
the old one. Source: `04-calculus.tex:36–77,95–127,223–241,663–694,1089–1144`. -/
def affineServedChart {K : PacketCore Tag F n b} (V : ServedChart K) : ServedChart (affineCore b c L K) where
  chart := affineCore b c L V.chart
  background := congrArg (fun g sign j l => affinePull b c L (g sign j l)) V.background
  logarithm := congrArg (fun g sign j l => affinePull b c L (g sign j l)) V.logarithm
  lift x hx := V.lift (affinePacketInput k b c L x) hx
  level := V.level
  level_nonneg := V.level_nonneg
  region := V.region
  slow := slowBackgrounds_affine L V.slow
  served := chartFrameServed_affine L V.served
  mark := V.mark
  order := V.order
  power := V.power
  room := V.room
  serves_at_power p low high := servesFrame_affine L (V.serves_at_power p low high)
  first_mark := firstMarks_affine L V.first_mark

theorem affineServedChart_chart {K : PacketCore Tag F n b} (V : ServedChart K) :
    (affineServedChart (c := c) L V).chart = affineCore b c L V.chart := rfl

#print axioms growthAt_affine
#print axioms affineMember
#print axioms affine_grows
#print axioms servesTrialsAt_affine
#print axioms servesFrame_affine
#print axioms slowBackgrounds_affine
#print axioms affineServedChart

end Hilbert16.CleanRoom.AffineListed
