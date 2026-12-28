import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFrameFields
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSourceFamilies
/-! # Zero-prefix control on the window, and the coverage of the output from its members

The members' zero prefix of a depth is read on the room of the band of that depth, on the fringe of
the band before it, and at the last depth wherever it is evaluated. The zero-prefix control on the
window of a family is a closed ball inside the domain of the operation, about which the members'
zero-prefix tuple lies within half the radius at every such point of the window, and a common bound
of the jets of positive length of the zero prefixes there. With the members' coverage of the
labels which the output reads, it gives the coverage of every demanded output raw. Finitely many
thresholds and constants, each admissible for one index, combine into one.
Source: `04-calculus.tex:46–77,197–209,245–285,569–586,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-! ## Lifts at a depth -/

theorem raw_lift_depth {C' : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C' T) (sign : Bool) (d : Fin (m + 1))
    (ν : Space d.val) : (E.raw sign ⟨d, ν⟩).lift = depthLift E sign d := by
  induction d using Fin.lastCases with
  | last =>
    rw [depthLift_last]
    exact E.raw_terminal_lift sign ν
  | cast j =>
    rw [depthLift_castSucc]
    exact E.raw_lift sign j ν

theorem depthLift_congr {C₁ C₂ : PacketCore Tag F n b} {R₁ R₂ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂} (E₁ : PacketEvaluation C₁ T₁)
    (E₂ : PacketEvaluation C₂ T₂) (sign : Bool) (hl : ∀ j, E₁.lift sign j = E₂.lift sign j)
    (ht : E₁.terminalLift sign = E₂.terminalLift sign) (d : Fin (m + 1)) :
    depthLift E₁ sign d = depthLift E₂ sign d := by
  induction d using Fin.lastCases with
  | last => rw [depthLift_last, depthLift_last, ht]
  | cast j => rw [depthLift_castSucc, depthLift_castSucc, hl]

/-! ## Where the zero prefixes are read -/

/-- Every owner region lies at or below the side of its room. -/
theorem ownerRegion_subset_belowSide {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (sign : Bool) (j : Fin m) (r : PacketRegion) :
    T.ownerRegion sign j r ⊆ (T.geometry.room sign j).belowSide := by
  cases r
  · exact fun _ hz => hz
  · intro z hz
    change z ∈ (T.geometry.room sign j).collar at hz
    obtain ⟨hdom, hc⟩ := hz
    have hstart : (T.geometry.room sign j).start < z.re := hdom.1
    have hord := (T.geometry.room sign j).ordered z.re hstart
    have hw := (T.geometry.room sign j).side_positive z.re hstart
    have hc' := (abs_lt.mp hc).2
    exact ⟨hdom, by linarith [hord.2.1]⟩
  · exact fun _ hz => BandRoom.fringe_subset_belowSide _ hz

/-- The members' zero prefix of a depth is read at a point of their domains which lies at or below
the side of the band of that depth, in the fringe of the band before it, or, at the last depth, in
any room. -/
def ZeroPrefixReadAt {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (members : ∀ e, PacketEvaluation (A.core e) T) (sign : Bool) (d : Fin (m + 1)) (z : ℂ) :
    Prop :=
  (∀ e, z ∈ (members e).domain sign ⟨d, 0⟩) ∧
    ((∃ hd : d.val < m, z ∈ (T.geometry.room sign ⟨d.val, hd⟩).belowSide) ∨
      (∃ j : Fin m, j.val + 1 = d.val ∧ z ∈ (T.geometry.room sign j).fringe) ∨
      (d.val = m ∧ ∃ (sg : Bool) (j : Fin m), z ∈ (T.geometry.room sg j).domain))

theorem mainDemand_room {R S : PacketRequest m n k b} {T : PacketTest F n b R} {sign : Bool}
    {α : PacketLabel m} {z : ℂ} (hd : T.MainDemandAt S sign α z) :
    ∃ j, z ∈ (T.geometry.room sign j).domain := by
  rcases hd with ⟨j, _, _, _, hz⟩ | ⟨v, _, _, hs, _, _, hz⟩
  · exact ⟨j, T.ownerRegion_subset_domain sign j .band hz⟩
  · subst hs
    exact ⟨v.owner, T.ownerRegion_subset_domain _ _ _ hz⟩

/-- A demanded raw label is read where the members' zero prefix of its depth is read. -/
theorem readAt_of_mainDemand {R S : PacketRequest m n k b} {T : PacketTest F n b R}
    (members : ∀ e, PacketEvaluation (A.core e) T) {sign : Bool} {d : Fin (m + 1)}
    {μ : Space d.val} {z : ℂ} (hd : T.MainDemandAt S sign ⟨d, μ⟩ z)
    (hdom : ∀ e, z ∈ (members e).domain sign ⟨d, 0⟩) : ZeroPrefixReadAt T members sign d z := by
  refine ⟨hdom, ?_⟩
  rcases hd with ⟨j, p, hα, _, hz⟩ | ⟨v, _, _, hs, hlab, hown, hz⟩
  · have hdj : d = j.castSucc := congrArg Sigma.fst hα
    subst hdj
    exact Or.inl ⟨j.isLt, hz⟩
  · subst hs
    have hd' : v.label.1 = d := by rw [hlab]
    rcases hown with ho | ⟨ho, hr⟩ | ho
    · have hlt : d.val < m := by
        rw [← hd', ← ho]
        exact v.owner.isLt
      have hj : (⟨d.val, hlt⟩ : Fin m) = v.owner :=
        Fin.ext (show d.val = v.owner.val by rw [← hd', ← ho])
      refine Or.inl ⟨hlt, ?_⟩
      rw [hj]
      exact ownerRegion_subset_belowSide T _ _ _ hz
    · refine Or.inr (Or.inl ⟨v.owner, by rw [ho, hd'], ?_⟩)
      rw [hr] at hz
      exact hz
    · exact Or.inr (Or.inr ⟨by rw [← hd']; exact ho, _, _, T.ownerRegion_subset_domain _ _ _ hz⟩)

/-! ## The zero-prefix control on a window -/

/-- **Zero-prefix control on the window of a family.** A closed ball inside the domain of the
operation, about which the members' zero-prefix tuple lies within half the radius at every point
of the window where it is read, and a common bound there of the jets of positive length up to `r`
of the members' zero prefixes. -/
structure ZeroPrefixWindow (H : RegularOperation A B) {O : PacketRequest m n k b} {ι : Type}
    (fam : ControlledPacketTests F b O ι) (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i))
    (Hw : RateThreshold m) (r : ℕ) where
  center : ComplexSpace s
  radius : ℝ
  radius_positive : 0 < radius
  ball : Metric.closedBall center radius ⊆ H.domain
  jetBound : ℝ
  jetBound_one : 1 ≤ jetBound
  admit : ∀ i sign (d : Fin (m + 1)) (z : ℂ), (fam.test i).InWindow Hw z.re →
    ZeroPrefixReadAt (fam.test i) (Em i) sign d z →
      (fun e => ((Em i e).raw sign ⟨d, 0⟩).jet [] z) ∈ Metric.closedBall center (radius / 2)
  base : ∀ i sign (d : Fin (m + 1)) (z : ℂ), (fam.test i).InWindow Hw z.re →
    ZeroPrefixReadAt (fam.test i) (Em i) sign d z →
      ∀ e (w : List (ComplexDerivativeSlot (n + k))), 1 ≤ w.length → w.length ≤ r →
        ‖((Em i e).raw sign ⟨d, 0⟩).jet w z‖ ≤ jetBound

/-- With no members the zero-prefix control holds on every window. -/
theorem zeroPrefixWindow_of_no_members {A₀ : PacketTuple C 0}
    {B₀ : ∀ i, ZeroCoefficientData (A₀.core i)} (H : RegularOperation A₀ B₀)
    {O : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι)
    (Em : ∀ i e, PacketEvaluation (A₀.core e) (fam.test i)) (Hw : RateThreshold m) (r : ℕ) :
    Nonempty (ZeroPrefixWindow H fam Em Hw r) := by
  obtain ⟨y, hy⟩ : H.domain.Nonempty := ⟨_, H.limiting_tuple⟩
  refine ⟨⟨y, 1, one_pos, ?_, 1, le_rfl, ?_, ?_⟩⟩
  · intro x _
    rw [Subsingleton.elim x y]
    exact hy
  · intro i sign d z _ _
    rw [Metric.mem_closedBall, Subsingleton.elim (fun e => ((Em i e).raw sign ⟨d, 0⟩).jet [] z) y,
      dist_self]
    norm_num
  · intro i sign d z _ _ e
    exact e.elim0

/-! ## Coverage of the output from its members -/

section Covers

variable (H : RegularOperation A B) {R O : PacketRequest m n k b}
  (h : R.Refines O) (htay : R.taylorOrder = O.taylorOrder) (hsrc : (sourceRequest A R).Refines O)
  {ι : Type} (fam : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (fam.test i))
  (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i))

include hsrc in
/-- **Coverage of the output.** At a point of the weakened window of a threshold stronger than the
members' and the window's, every demanded raw label of the output is evaluated: the members cover
the labels which it reads, and their zero-prefix tuple lies in the domain of the operation. -/
theorem output_covers (BM : ∀ e, DifferentiatedPacketBounds fam (fun i => Em i e))
    {Hw : RateThreshold m} {r : ℕ} (W : ZeroPrefixWindow H fam Em Hw r)
    (hlift : ∀ i e sign j, (Em i e).lift sign j = (E i).lift sign j)
    (hterm : ∀ i e sign, (Em i e).terminalLift sign = (E i).terminalLift sign)
    {Hc : RateThreshold m}
    (hcM : ∀ e i u, Hc.Ready (fam.test i).path u → (BM e).threshold.Ready (fam.test i).path u)
    (hcW : ∀ i u, Hc.Ready (fam.test i).path u → Hw.Ready (fam.test i).path u)
    (i : ι) (sign : Bool) (α : PacketLabel m) (z : ℂ)
    (hz : ((fam.weaken h htay).test i).InWindow Hc z.re)
    (hd : ((fam.weaken h htay).test i).MainDemandAt R sign α z) :
    z ∈ outputDomain H ((fam.weaken h htay).test i) ((E i).weaken h)
      (fun e => (Em i e).weaken h) sign α := by
  obtain ⟨d, μ⟩ := α
  have hmem : ∀ e, ∀ β ∈ sourcePrefixes A sign d μ, z ∈ (Em i e).domain sign ⟨d, β⟩ :=
    fun e β hβ =>
      ((BM e).coverage i z (inWindow_weaken (T := fam.test i) h (hcM e i) hz)).1 sign ⟨d, β⟩
        (sourceRequest_mainDemandAt hsrc h (T := fam.test i) hd hβ)
  have hd₀ : (fam.test i).MainDemandAt R sign ⟨d, μ⟩ z :=
    PacketTest.mainDemandAt_mono ((fam.test i).ownerRegion_weaken_subset h) hd
  obtain ⟨j, hroom⟩ := mainDemand_room hd₀
  have hcut : (fam.test i).workingAnchor - O.backstep ≤ z.re :=
    (sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 _).trans hz.1
  have hread : ZeroPrefixReadAt (fam.test i) (Em i) sign d z :=
    readAt_of_mainDemand (Em i) hd₀ (fun e => hmem e 0 (zero_mem_sourcePrefixes A sign d μ))
  have hball := W.admit i sign d z ⟨hcut, hcW i _ hz.2⟩ hread
  refine ⟨⟨⟨((fam.test i).full_ordinary_range sign j z hroom hcut).1,
    (fam.test i).geometry.path_domain sign j hroom⟩, ?_⟩, fun e β hβ => hmem e β hβ⟩
  refine rawCoverage_of_members H (membersCover_of_evaluations H (fun e => (Em i e).weaken h)
    (fun e β hβ => hmem e β hβ) (fun e β => ?_) (W.ball ?_))
  · show (((Em i e).weaken h).raw sign ⟨d, β⟩).lift = depthLift ((E i).weaken h) sign d
    rw [raw_lift_depth]
    exact depthLift_congr _ _ sign (fun j => hlift i e sign j) (hterm i e sign) d
  · exact Metric.closedBall_subset_closedBall (half_le_self W.radius_positive.le) hball

end Covers

/-! ## Common thresholds and constants -/

/-- **One threshold and one constant for finitely many indices.** If each index of a finite set
has a threshold with comparisons of the family and a positive constant at which a property holds,
and the property passes to stronger thresholds and larger constants, one threshold and one
constant serve all. -/
theorem exists_common_bound {O : PacketRequest m n k b} {ι : Type}
    (fam : ControlledPacketTests F b O ι) {X : Type} (S : Finset X)
    (P : X → RateThreshold m → ℝ → Prop)
    (mono : ∀ x (H₀ H₁ : RateThreshold m) (K₀ K₁ : ℝ),
      (∀ i u, H₁.Ready (fam.test i).path u → H₀.Ready (fam.test i).path u) → K₀ ≤ K₁ →
        P x H₀ K₀ → P x H₁ K₁)
    (hS : ∀ x ∈ S, ∃ (H : RateThreshold m) (K : ℝ), 0 < K ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧ P x H K) :
    ∃ (H : RateThreshold m) (K : ℝ), 0 < K ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧ ∀ x ∈ S, P x H K := by
  classical
  revert hS
  refine Finset.induction_on S ?_ ?_
  · intro _
    exact ⟨⟨[]⟩, 1, one_pos, fun e he => by simp at he, fun x hx => by simp at hx⟩
  · intro a S _ ih hS
    obtain ⟨H₁, K₁, hK₁, he₁, hP₁⟩ := hS a (Finset.mem_insert_self a S)
    obtain ⟨H₂, K₂, _, he₂, hP₂⟩ := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
    refine ⟨⟨H₁.comparisons ++ H₂.comparisons⟩, max K₁ K₂, lt_max_of_lt_left hK₁, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact he₁ e he
      · exact he₂ e he
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact mono _ H₁ _ K₁ _ (fun i u hu e he => hu e (List.mem_append_left _ he))
          (le_max_left _ _) hP₁
      · exact mono _ H₂ _ K₂ _ (fun i u hu e he => hu e (List.mem_append_right _ he))
          (le_max_right _ _) (hP₂ x hx)

#print axioms raw_lift_depth
#print axioms readAt_of_mainDemand
#print axioms zeroPrefixWindow_of_no_members
#print axioms output_covers
#print axioms exists_common_bound

end Hilbert16.CleanRoom.PositiveAnalytic
