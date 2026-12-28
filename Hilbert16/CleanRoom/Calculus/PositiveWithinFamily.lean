import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CarriedOnInputs
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.VerticalFreeJets
import Hilbert16.FlagPaths.CxValues
import Hilbert16.FlagPaths.TaylorPoly
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.RequestRooms.AngularRooms
/-! # One family of all members within the controls

For a set of controls `K` (`FamilyControls`) and a Taylor constant `c` with moduli `μ`, the single members within the
controls form one controlled family: its index is the set of single carried families within `K` whose Taylor controls
are within `c` and `μ`, with a seed whose lifts are the marks of the free logarithms. Its common constants are those of
the controls and its threshold is the one of a family within the controls, whose comparisons are those of the
controls. Every family within the controls is a reindexing of it, member by member. Its growth comes from the Taylor
remainder, the common bound and the buffer exponent (`RateFamily.exists_derivative_bound`).
Source: `03-separation.tex:36–54,91–101,191–204`; `04-calculus.tex:34–62,746–786`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The Taylor controls of a family within a constant and moduli: one Taylor control of its ordinary tests at the
Taylor order of its request, with its constant at most `c` and its small jets below `μ`. -/
def TaylorWithin {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) (c : ℝ)
    (μ : ℝ → VanishingModulus) : Prop :=
  ∃ T : OrdinaryTaylorControl A R.taylorOrder, T.constant ≤ c ∧ ∀ L u, (T.smallJets L).value u ≤ (μ L).value u

/-- Taylor control passes to every reindexing of a family. -/
def taylorControlReindex {R : PacketRequest m n k b} {ι κ : Type} {A : ControlledPacketTests F b R ι} {M : ℕ}
    (T : OrdinaryTaylorControl A M) (index : κ → ι) : OrdinaryTaylorControl (A.reindex index) M where
  constant := T.constant
  constant_positive := T.constant_positive
  smallJets := T.smallJets
  real_jet_bound i := T.real_jet_bound (index i)
  positive_jet_small L i := T.positive_jet_small L (index i)
  comparison i := T.comparison (index i)

theorem TaylorWithin.reindex {R : PacketRequest m n k b} {ι κ : Type} {A : ControlledPacketTests F b R ι} {c : ℝ}
    {μ : ℝ → VanishingModulus} (h : TaylorWithin A c μ) (index : κ → ι) : TaylorWithin (A.reindex index) c μ := by
  obtain ⟨T, hc, hμ⟩ := h
  exact ⟨taylorControlReindex T index, hc, hμ⟩

/-- A family within controls stays within them after every reindexing. -/
theorem withinControls_reindex {R : PacketRequest m n k b} {ι κ : Type} {A : ControlledPacketTests F b R ι}
    {K : FamilyControls m} (h : A.WithinControls K) (index : κ → ι) : (A.reindex index).WithinControls K where
  common := h.common
  polylog := h.polylog
  buffer := h.buffer
  start := h.start
  anchor := h.anchor
  side := h.side
  rooms i := h.rooms (index i)
  rates := h.rates
  error := h.error
  smallJets := h.smallJets
  cap d e c next before leading free ε pos i := h.cap d e c next before leading free ε pos (index i)
  slow i := h.slow (index i)
  explicit i := h.explicit (index i)
  floor i := h.floor (index i)
  buffers i := h.buffers (index i)
  jets := by
    obtain ⟨T, hc, hμ⟩ := h.jets
    exact ⟨taylorControlReindex T index, hc, hμ⟩
  drift i := h.drift (index i)
  taylor := ⟨h.taylor.1, fun i => h.taylor.2 (index i)⟩

/-- The comparisons of two families within the same controls whose comparisons are rates and gaps agree. -/
theorem withinControls_mem {R R' : PacketRequest m n k b} {ι ι' : Type} {A : ControlledPacketTests F b R ι}
    {A' : ControlledPacketTests F b R' ι'} {K : FamilyControls m} (h : A.WithinControls K) (h' : A'.WithinControls K)
    (rates : ∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) {e : RateExpression m × ℝ}
    (he : e ∈ A.threshold.comparisons) : e ∈ A'.threshold.comparisons :=
  ((h'.rates e).mp ((h.rates e).mpr ⟨he, rates e he⟩)).1

/-- The ordinary derivatives of a family within controls are bounded on its rooms by the Taylor constant and the common
bound of the controls. -/
theorem withinControls_deriv_bound {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {K : FamilyControls m} (h : A.WithinControls K) (i : ι) (sign : Bool) (band : Fin m) (z : ℂ)
    (inside : z ∈ ((A.test i).geometry.room sign band).domain) :
    ‖deriv (A.test i).ordinary.value z‖ ≤ K.taylor * max 0 (K.common ^ 2) + K.taylor := by
  obtain ⟨nonneg, taylor⟩ := h.taylor
  have height := controlledFamily_height_square A K.common h.common
  let O := (A.test i).ordinary
  have domain : z ∈ O.domain := ((A.test i).room_ordinary_range inside).1
  have point : (z.re : ℂ) + Complex.I * z.im = z := by rw [mul_comm Complex.I, Complex.re_add_im]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  let f := fun w => O.value w j
  let ref := fun w => (O.real_reference w j : ℂ)
  have differential : HasDerivAt O.value (deriv O.value z) z :=
    (O.holomorphic z domain).differentiableAt.hasDerivAt
  have component : deriv f z = deriv O.value z j :=
    ((ContinuousLinearMap.proj j : ComplexSpace n →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt z differential).deriv
  have analytic : AnalyticOnNhd ℂ f O.domain := fun w hw => (analyticAt_pi_iff.mp (O.holomorphic w hw)) j
  have vertical : realJet 1 (fun y => f ((z.re : ℂ) + Complex.I * y)) z.im = Complex.I * deriv f z := by
    have line : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := by rw [← mul_comm Complex.I, point]
    simpa only [← mul_comm Complex.I, pow_one, iteratedDeriv_one, point] using
      holomorphicLine_realJet O.domain_open analytic z.im Complex.I (z.re : ℂ) 1 (by rwa [line])
  have linear : realJet 1 (realTaylor 1 ref z.re) z.im = Complex.I * realJet 1 ref z.re := by
    norm_num [Hilbert16.FlagPaths.realJet_realTaylor, Finset.sum_range_succ]
  obtain ⟨jets, control⟩ := taylor i sign band j z.re z.im (point.symm ▸ inside)
  have slope := jets 1 le_rfl (le_max_left _ _)
  have error := control 1 1 (le_max_left _ _) le_rfl le_rfl
  change ‖realJet 1 (fun y => f ((z.re : ℂ) + Complex.I * y)) z.im -
    realJet 1 (realTaylor 1 ref z.re) z.im‖ ≤ K.taylor * |z.im| ^ (1 + 1 - 1) at error
  rw [vertical, linear, ← mul_sub, norm_mul, Complex.norm_I, one_mul,
    show 1 + 1 - 1 = (1 : ℕ) from rfl, pow_one] at error
  rw [← component]
  exact ((norm_le_norm_sub_add _ _).trans (add_le_add error slope)).trans
    (add_le_add (mul_le_mul_of_nonneg_left ((height i sign band z inside).trans (le_max_right _ _)) nonneg) le_rfl)

/-- A single member within the controls: a single carried family within `K` whose Taylor control is within `c` and
`μ` at the earlier request, with a seed on the literal working restriction whose lifts are the marks of the free logarithm. -/
structure WithinMember {C : PacketCore Tag F n b} (D : PacketData C) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (W : PacketRequest m n k b) {Q : PacketRequest m n k b} (fit : Q.Refines W)
    (K : FamilyControls m) (c : ℝ) (μ : ℝ → VanishingModulus) where
  family : ControlledPacketTests F b W Unit
  seed : PacketFlagEvaluation C ((family.test ()).weaken fit)
  within : family.WithinControls K
  taylor : TaylorWithin family c μ
  carried : D.carrier.Carries family
  lift : seed.lift = mark (family.test ()).path.freeLog

section Family

variable {C : PacketCore Tag F n b} (D : PacketData C) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
  (W : PacketRequest m n k b) {Q : PacketRequest m n k b} (fit : Q.Refines W)
  (K : FamilyControls m) (c : ℝ) (μ : ℝ → VanishingModulus)

/-- The family of all single members within the controls, with the threshold of a family `A₀` within the controls
whose comparisons are rates and gaps. -/
def withinFamily {ι₀ : Type} (A₀ : ControlledPacketTests F b W ι₀) (h₀ : A₀.WithinControls K)
    (rates₀ : ∀ e ∈ A₀.threshold.comparisons, RateGapExpression e.1) :
    ControlledPacketTests F b W (WithinMember D mark W fit K c μ) where
  test x := x.family.test ()
  ordinary_forward_strip x := x.family.ordinary_forward_strip ()
  ordinary_room_width x := x.family.ordinary_room_width ()
  startFloor := K.start
  start_floor x sign j hj := by
    have h := x.family.start_floor () sign j hj
    have hs := x.within.start
    linarith
  anchorFloor := K.anchor
  anchor_floor x := by
    have h := x.family.anchor_floor ()
    have hs := x.within.anchor
    linarith
  polylogBound := K.polylog
  polylog_bound x := (x.family.polylog_bound ()).trans x.within.polylog
  bufferBound := K.buffer
  buffer_bound x := (x.family.buffer_bound ()).trans x.within.buffer
  free_rules x := x.family.free_rules ()
  cap_control := FamilyCapControlWith.capControl (U := K.cap)
    fun d e c' next before leading free ε pos x => x.within.cap d e c' next before leading free ε pos ()
  commonBound := max K.common 1
  commonBound_positive := lt_max_of_lt_right one_pos
  smallJets := K.smallJets
  threshold := A₀.threshold
  logarithm_comparisons := A₀.logarithm_comparisons
  speed_comparisons := A₀.speed_comparisons
  gap_comparisons := A₀.gap_comparisons
  speed_gap_comparisons := A₀.speed_gap_comparisons
  comparisons_diverge x e he := x.family.comparisons_diverge () e (withinControls_mem h₀ x.within rates₀ he)
  ordinary_jet_bound x j a ha u hu hw :=
    (x.family.ordinary_jet_bound () j a ha u hu hw).trans (x.within.common.trans (le_max_left _ _))
  positive_jet_small L x j a ha hM u hu hw hL :=
    (x.family.positive_jet_small L () j a ha hM u hu hw hL).trans (x.within.smallJets L u)
  backgroundControl x := x.family.backgroundControl ()
  background_domain x := x.family.background_domain ()
  background_value x := x.family.background_value ()
  background_reference x := x.family.background_reference ()
  background_bound x sign j l :=
    (x.family.background_bound () sign j l).trans (x.within.common.trans (le_max_left _ _))
  geometry_bound x := (x.family.geometry_bound ()).trans (x.within.common.trans (le_max_left _ _))
  geometry_error := K.error
  geometry_error_bound x u hu := (x.family.geometry_error_bound () u hu).trans (x.within.error u)
  individual_return V hV hb x := x.family.individual_return V hV hb ()
  ordinary_room_growth := OrdinaryRoomGrowth.of_deriv_bound (fun x : WithinMember D mark W fit K c μ => x.family.test ())
    A₀.threshold K.buffer (fun x => (x.family.buffer_bound ()).trans x.within.buffer)
    (K.taylor * max 0 (K.common ^ 2) + K.taylor)
    fun x sign j z hz _ _ => withinControls_deriv_bound x.within () sign j z hz
  ordinary_room_drift := ⟨K.drift, fun x => x.within.drift ()⟩
  ordinary_derivative_taylor := ⟨K.taylor, h₀.taylor.1, fun x => x.within.taylor.2 ()⟩

variable {ι₀ : Type} (A₀ : ControlledPacketTests F b W ι₀) (h₀ : A₀.WithinControls K)
  (rates₀ : ∀ e ∈ A₀.threshold.comparisons, RateGapExpression e.1)

/-- The Taylor control of the family of all members within the controls. -/
def withinTaylor : OrdinaryTaylorControl (withinFamily D mark W fit K c μ A₀ h₀ rates₀) W.taylorOrder where
  constant := max c 1
  constant_positive := lt_max_of_lt_right one_pos
  smallJets := μ
  real_jet_bound x j a ha u hu hf := by
    obtain ⟨T, hc, -⟩ := x.taylor
    exact (T.real_jet_bound () j a ha u hu hf).trans (hc.trans (le_max_left _ _))
  positive_jet_small L x j a ha hM u hu hf hL := by
    obtain ⟨T, -, hμ⟩ := x.taylor
    exact (T.positive_jet_small L () j a ha hM u hu hf hL).trans (hμ L u)
  comparison x sign band j u v hin hf := by
    obtain ⟨T, hc, -⟩ := x.taylor
    exact (T.comparison () sign band j u v hin hf).trans
      (mul_le_mul_of_nonneg_right (hc.trans (le_max_left _ _)) (by positivity))

theorem withinFamily_angular : (withinFamily D mark W fit K c μ A₀ h₀ rates₀).InAngularRooms :=
  ⟨K.angles, h₀.side, fun x => x.within.rooms ()⟩

theorem withinFamily_carried : D.carrier.Carries (withinFamily D mark W fit K c μ A₀ h₀ rates₀) where
  tuned x := x.carried.tuned ()
  side_power x := x.carried.side_power ()
  references x := x.carried.references ()
  taylor := ⟨withinTaylor D mark W fit K c μ A₀ h₀ rates₀⟩

theorem withinFamily_rates :
    ∀ e ∈ (withinFamily D mark W fit K c μ A₀ h₀ rates₀).threshold.comparisons, RateGapExpression e.1 :=
  rates₀

/-- The family of all members within the controls is within the controls with the common bound at least one and the
Taylor constant at least `max c 1`, when the moduli `μ` of the Taylor controls are below those of the controls. -/
theorem withinFamily_within (hμ : ∀ L u, (μ L).value u ≤ (K.smallJets L).value u) :
    (withinFamily D mark W fit K c μ A₀ h₀ rates₀).WithinControls { K with common := max K.common 1, jets := max c 1 } where
  common := le_rfl
  polylog := le_rfl
  buffer := le_rfl
  start := le_rfl
  anchor := le_rfl
  side := h₀.side
  rooms x := x.within.rooms ()
  rates := h₀.rates
  error _ := le_rfl
  smallJets _ _ := le_rfl
  cap d e c' next before leading free ε pos x := x.within.cap d e c' next before leading free ε pos ()
  slow x := x.within.slow ()
  explicit x := x.within.explicit ()
  floor x := x.within.floor ()
  buffers x := x.within.buffers ()
  jets := ⟨withinTaylor D mark W fit K c μ A₀ h₀ rates₀, le_rfl, hμ⟩
  drift x := x.within.drift ()
  taylor := ⟨h₀.taylor.1, fun x => x.within.taylor.2 ()⟩

/-- A member of a family within the controls, as a member of the family of all members within the controls. -/
def withinEmbed {ι : Type} (A : ControlledPacketTests F b W ι)
    (seed : ∀ i, PacketFlagEvaluation C ((A.test i).weaken fit))
    (hA : A.WithinControls K) (tA : TaylorWithin A c μ) (carried : D.carrier.Carries A)
    (lifts : ∀ i, (seed i).lift = mark (A.test i).path.freeLog) (i : ι) : WithinMember D mark W fit K c μ where
  family := A.reindex fun _ => i
  seed := seed i
  within := withinControls_reindex hA _
  taylor := tA.reindex _
  carried := carried.reindex _ (by obtain ⟨T, -, -⟩ := tA; exact ⟨taylorControlReindex T _⟩)
  lift := lifts i

end Family

#print axioms TaylorWithin.reindex
#print axioms withinControls_reindex
#print axioms withinControls_mem
#print axioms withinControls_deriv_bound
#print axioms withinFamily
#print axioms withinTaylor
#print axioms withinFamily_angular
#print axioms withinFamily_carried
#print axioms withinFamily_within
#print axioms withinEmbed

end Hilbert16.CleanRoom
