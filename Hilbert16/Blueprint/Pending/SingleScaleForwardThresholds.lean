import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OneScaleControlledTests
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.IndependentAnchorDivergence
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.JoinEnvelope
namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

private lemma single_reference_log_eq (P : FreePath singleFreeSignature) (u : ℝ) (hu : P.start < u) :
    P.referenceLog 0 u = Real.exp u := by
  have hs : P.smallestNode = 0 := Subsingleton.elim _ _
  simpa only [hs] using P.smallest_log u hu

private lemma single_rate_eq (P : FreePath singleFreeSignature) (u : ℝ) (hu : P.start < u) :
    P.rate 0 u = Real.exp u := by
  have hs : P.smallestNode = 0 := Subsingleton.elim _ _
  have heq : P.referenceLog 0 =ᶠ[𝓝 u] Real.exp :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds hu) (fun v hv => by
      change P.referenceLog 0 v = Real.exp v
      simpa only [hs] using P.smallest_log v hv)
  simpa only [FreePath.rate, Real.deriv_exp] using heq.deriv_eq

private lemma eval_eq_of_same_log {P Q : FreePath singleFreeSignature}
    (logs : P.referenceLog = Q.referenceLog) (e : RateExpression 1)
    (free : e.ClockFree) (u : ℝ) : e.eval P u = e.eval Q u := by
  induction e <;> simp_all only [RateExpression.ClockFree, RateExpression.eval,
    FreePath.scale, FreePath.rate]

private lemma referenceLog_of_heq {n : ℕ} {b : Space n} {R W : PacketRequest 1 n 1 b}
    {T : PacketTest singleFreeSignature n b R} {U : PacketTest singleFreeSignature n b W}
    (req : R = W) (tests : HEq T U) (clock : T.path.referenceLog = fun _ => Real.exp) :
    U.path.referenceLog = fun _ => Real.exp := by
  subst W
  exact (eq_of_heq tests) ▸ clock

private lemma single_rate_bound
    {Tag : Type} {n : ℕ} {b : Space n}
    {C : PacketCore Tag singleFreeSignature n b}
    {R : PacketRequest 1 n 1 b} {T : PacketTargets C R}
    {expressions : List (RateExpression 1)}
    (I : IndependentAnchorTests T expressions) (q : ℕ) (i : Fin 1) (u : ℝ)
    (hu : (I.family.test q).geometry.commonStart < u) :
    (I.family.test q).path.referenceLog i u ≤ 1 * (I.family.test q).path.rate i u := by
  have hs : (I.family.test q).path.start < u :=
    (I.family.test q).geometry.path_start.trans_lt hu
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rw [single_reference_log_eq _ u hs, single_rate_eq _ u hs, one_mul]

private lemma list_eventually_ready {P : FreePath singleFreeSignature} (L : List (RateExpression 1 × ℝ))
    (h : ∀ e ∈ L, ∃ U : ℝ, ∀ u ≥ U, e.2 ≤ e.1.eval P u) :
    ∃ U : ℝ, ∀ u ≥ U, ∀ e ∈ L, e.2 ≤ e.1.eval P u := by
  induction L with
  | nil =>
    exact ⟨0, fun u _ e he => False.elim (List.not_mem_nil he)⟩
  | cons e es ih =>
    have he_mem : e ∈ e :: es := by simp
    obtain ⟨U1, hU1⟩ := h e he_mem
    have hes : ∀ x ∈ es, ∃ U : ℝ, ∀ u ≥ U, x.2 ≤ x.1.eval P u :=
      fun x hx => h x (List.mem_cons_of_mem e hx)
    obtain ⟨U2, hU2⟩ := ih hes
    refine ⟨max U1 U2, fun u hu x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hU1 u (le_trans (le_max_left U1 U2) hu)
    · exact hU2 u (le_trans (le_max_right U1 U2) hu) x hx'

/-- The selected one-scale paths use the entire exponential clock. A comparison
without an anchor term therefore agrees with the comparison on the first path
throughout each fixed backstep, including the spare unit before the cut.
Source: 02-flags.tex:288–295,366–407, 03-separation.tex:91–112. -/
theorem IndependentAnchorTests.single_scale_uniform_forward_thresholds
    {Tag : Type} {n : ℕ} {b : Space n}
    {C : PacketCore Tag singleFreeSignature n b}
    {R : PacketRequest 1 n 1 b} {T : PacketTargets C R}
    {expressions : List (RateExpression 1)}
    (I : IndependentAnchorTests T expressions)
    (clock : ∀ q, (I.family.test q).path.referenceLog = fun _ => Real.exp) :
    I.family.UniformForwardThresholds := by
  intro H hH backstep hb
  set P0 := (I.family.test 0).path
  have hready0 : ∀ e ∈ H.comparisons, ∃ U : ℝ, ∀ u ≥ U, e.2 ≤ e.1.eval P0 u := by
    intro e he
    obtain ⟨t, ht, he_eq⟩ := hH e he
    have hdiv := I.family.comparisons_diverge 0 t ht
    obtain ⟨U, hU⟩ := Filter.tendsto_atTop_atTop.mp hdiv e.2
    refine ⟨U, fun u hu => ?_⟩
    have hu' := hU u hu
    rw [he_eq]
    exact hu'
  obtain ⟨U_H, hU_H⟩ := list_eventually_ready H.comparisons hready0
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp I.workingAnchor_tendsto_atTop (U_H + backstep)
  refine ⟨N, fun q hq u hu => ?_⟩
  have hu_H : U_H ≤ u := by linarith [hN q hq]
  intro e he
  have hfree : e.1.ClockFree := by
    obtain ⟨t, ht, he_eq⟩ := hH e he
    rw [he_eq]
    exact I.threshold_clockFree t ht
  have heval_eq : e.1.eval (I.family.test q).path u = e.1.eval P0 u :=
    eval_eq_of_same_log ((clock q).trans (clock 0).symm) e.1 hfree u
  rw [heval_eq]
  exact hU_H u hu_H e he

/-- On the single free signature, anchor production with the entire exponential clock
supplies `UniformForwardThresholds` on the same chosen family via
`IndependentAnchorTests.single_scale_uniform_forward_thresholds`; request-level
label growth on every anchor family and on every selected state, the
anchor production inside ordinary subspaces, and the family clauses at the
rate constant `1` along the families that the source certifies (its own certificate `Certified`,
which gives label growth at `growthBound`), are supplied by the source. Its background
coefficients are defined on every room. -/
def UniformForwardAnchorProduction.of_single_scale
    {Tag : Type} {n : ℕ} {b : Space n}
    {C : PacketCore Tag singleFreeSignature n b}
    {plan : ∀ R : PacketRequest 1 n 1 b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan}
    (U : UniformAnchorProduction C plan V)
    (clock : ∀ h : V.History, ((V.state h).family.test ()).path.referenceLog = fun _ => Real.exp)
    (growthBound : PacketRequest 1 n 1 b → ℝ)
    (growthBound_sameShape : ∀ L L' : PacketRequest 1 n 1 b, L.SameGrowthShape L' →
      growthBound L = growthBound L')
    (hgrowth : UniformAnchorLabelGrowth C plan growthBound)
    (hstates : AvailabilityLabelGrowth V growthBound)
    (hsubspace : SubspaceAnchorProduction C plan V)
    (Certified : ∀ R : PacketRequest 1 n 1 b, SelectedHistoryFamily V 1 R → Prop)
    (hcertified : ∀ R (S : SelectedHistoryFamily V 1 R), Certified R S → S.LabelGrowth growthBound)
    (hfamilies : ForwardFamilyClauses V 1 growthBound Certified)
    (hbackground : ∀ R R' : PacketRequest 1 n 1 b, BackgroundRoomFits C R R') :
    UniformForwardAnchorProduction C plan V where
  targets := U.targets
  growthBound := growthBound
  growthBound_sameShape := growthBound_sameShape
  rateConstant := 1
  rateConstant_positive := one_pos
  produce := fun R T => by
    obtain ⟨I, hB, ⟨G⟩, history, hhist⟩ := U.produce R T
    exact ⟨I, hB, ⟨G⟩, I.single_scale_uniform_forward_thresholds
      (fun q => referenceLog_of_heq (hhist q).1 (hhist q).2.1 (clock (history q))),
      single_rate_bound I, fun L hL => hgrowth R T I L hL, history, fun q =>
        ⟨(hhist q).1, (hhist q).2.1, (hhist q).2.2,
          fun L hL => hstates.planned (history q) R (hhist q).1 L hL⟩⟩
  next_growth := hstates.next
  subspace_produce := fun p M R T hT => by
    obtain ⟨I, hProfile, hI, hB, hG, history, hhist⟩ := hsubspace p M R T hT
    obtain ⟨G⟩ := hG
    exact ⟨I, hProfile, hI, hB, ⟨G⟩, I.single_scale_uniform_forward_thresholds
      (fun q => referenceLog_of_heq (hhist q).1 (hhist q).2.1 (clock (history q))),
      single_rate_bound I, fun L hL => hgrowth R T I L hL, history, fun q =>
        ⟨(hhist q).1, (hhist q).2.1, (hhist q).2.2,
          fun L hL => hstates.planned (history q) R (hhist q).1 L hL⟩⟩
  certified := Certified
  certified_background := fun R _ _ => hbackground _ R
  certified_background_later := fun _ _ _ Q _ _ _ => hbackground _ Q
  certified_growth := hcertified
  forward_families := hfamilies

end Hilbert16.Blueprint
