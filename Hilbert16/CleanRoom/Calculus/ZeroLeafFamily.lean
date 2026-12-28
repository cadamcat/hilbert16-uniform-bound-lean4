import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.CleanedLastBand
import Hilbert16.CleanRoom.Calculus.DeletedChildInner
import Hilbert16.CleanRoom.Calculus.DeletedChildUpgrades
import Hilbert16.CleanRoom.Calculus.FringeInner
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.SelectedPlacementAlong
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroLeafAlong
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The deleted children of one family on the inner part of its fringe, past a distance from the cut

The zero-subtree decay in value of the deleted children of a zero-prefix transition before the last band, on the inner
part of the owning fringe of one family and past a distance `D₀` from the cuts of its members. By contradiction along
sequences of members and points at the levels `q` of the bounds' threshold and of every rate, reference logarithm and
gap: a certified family runs through the points along a subsequence (for the given distance), the zero-leaf chain on it
upgrades the deleted children, and the points lie on the selected fringes above their collars, once the chain keeps the
certified tests (rooms and logarithms), its selected angles are bounded above, and its members' starts and far
thresholds are passed a fixed distance behind the points and far out. Points within `D₀` of the cut are not reached by a
certified family, and no rate threshold says the distance from a working anchor, so the distance is a clause of its own.
Source: `03-separation.tex:50–56,91–112,1065–1116,1336–1427`; `04-calculus.tex:494–532,541–557`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation

section Levels

variable {m k : ℕ} {F : FlagSignature m k}

/-- Levels of the rates, the reference logarithms, their gaps and the gaps of the rates. -/
abbrev fullLevels (x : ℝ) : RateThreshold m := rateGapLevelThreshold m x

theorem fullLevels_ready {x : ℝ} {P : FreePath F} {u : ℝ} (h : (fullLevels (m := m) x).Ready P u) :
    (∀ j, x ≤ P.rate j u) ∧ (∀ j, x ≤ P.referenceLog j u) ∧
      (∀ i j : Fin m, i < j → x ≤ P.referenceLog i u - P.referenceLog j u) ∧
      ∀ i j : Fin m, i < j → x ≤ P.rate i u - P.rate j u := by
  have reaches (e : RateExpression m) (he : RateGapExpression e) : x ≤ e.eval P u :=
    h (e, x) (List.mem_map.mpr ⟨e, mem_allRateGapExpressions he, rfl⟩)
  refine ⟨fun j => reaches (.speed j) (Or.inr (Or.inl ⟨j, rfl⟩)),
    fun j => reaches (.logarithm j) (Or.inl ⟨j, rfl⟩), fun i j hij => ?_, fun i j hij => ?_⟩
  · have hgap := reaches (.add (.logarithm i) (.mul (.constant (-1)) (.logarithm j)))
      (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩)))
    simp only [RateExpression.eval] at hgap
    linarith
  · have hgap := reaches (.add (.speed i) (.mul (.constant (-1)) (.speed j)))
      (Or.inr (Or.inr (Or.inr ⟨i, j, hij, rfl⟩)))
    simp only [RateExpression.eval] at hgap
    linarith

/-- A threshold of rate and gap expressions is ready where every rate, reference logarithm and gap is at least a level
above its values. -/
theorem ready_of_levels {H : RateThreshold m} (hgap : ∀ e ∈ H.comparisons, RateGapExpression e.1) {P : FreePath F}
    {u L : ℝ} (hL : ∀ e ∈ H.comparisons, e.2 ≤ L) (h1 : ∀ j, L ≤ P.rate j u) (h2 : ∀ j, L ≤ P.referenceLog j u)
    (h3 : ∀ i j : Fin m, i < j → L ≤ P.referenceLog i u - P.referenceLog j u)
    (h4 : ∀ i j : Fin m, i < j → L ≤ P.rate i u - P.rate j u) : H.Ready P u := by
  intro e he
  refine (hL e he).trans ?_
  rcases hgap e he with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨i, j, hij, hj⟩ | ⟨i, j, hij, hj⟩
  · rw [hj]
    exact h2 j
  · rw [hj]
    exact h1 j
  · rw [hj]
    simp only [RateExpression.eval]
    linarith [h3 i j hij]
  · rw [hj]
    simp only [RateExpression.eval]
    linarith [h4 i j hij]

/-- The values of a finite list of comparisons are bounded. -/
theorem exists_comparison_bound (l : List (RateExpression m × ℝ)) : ∃ L : ℝ, ∀ e ∈ l, e.2 ≤ L := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨max a.2 L, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact le_max_left _ _
    · exact (hL e he).trans (le_max_right _ _)

end Levels

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type}

/-- The zero-subtree decay of the deleted children in value on the inner part of the fringe past the distance `D₀` from
the cuts (named leaf): on the owning fringe of the family past `H₀`, at the points at least `D₀` past the cut of their
member, in the inner part at `θ` and `A₁`, every negative child among the terms has value at most `K₀ exp (-c₀ V_j)`. -/
def ZeroSubtreeChildValueDecayInnerPast (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (t : TransitionRequest m) (terms : Finset ℝ) (θ A₁ c₀ K₀ : ℝ) (H₀ : RateThreshold m) (D₀ : ℝ) : Prop :=
  ∀ i, ∀ z ∈ (A.test i).admittedRegion H₀ t.sign t.band .fringe, (A.test i).workingAnchor - R.backstep + D₀ ≤ z.re →
    InnerVertical (A.test i) θ A₁ t.sign t.band z → ∀ a ∈ terms, a < 0 →
      ‖((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet [] z‖ ≤
        K₀ * Real.exp (-c₀ * (A.test i).path.joinCost t.band z.re)

/-- **The constants of one family by contradiction, past a distance from the cut.** As
`zeroSubtreeChildValueDecayInner_of_sequences`, for the points at least `D₀` past the cuts. -/
theorem zeroSubtreeChildValueDecayInnerPast_of_sequences (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (t : TransitionRequest m) (terms : Finset ℝ) (H : ℕ → RateThreshold m)
    (D₀ : ℝ)
    (along : ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ (A.test (i q)).admittedRegion (H q) t.sign t.band .fringe ∧
        (A.test (i q)).workingAnchor - R.backstep + D₀ ≤ (z q).re ∧
        InnerVertical (A.test (i q)) (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) t.sign t.band (z q)) →
      ChildValueDecayAlong A E t terms i z) :
    ∃ q : ℕ, ZeroSubtreeChildValueDecayInnerPast A E t terms (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1)
      (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) (H q) D₀ := by
  by_contra hno
  push_neg at hno
  have bad : ∀ q : ℕ, ∃ (i : ι) (z : ℂ), (z ∈ (A.test i).admittedRegion (H q) t.sign t.band .fringe ∧
      (A.test i).workingAnchor - R.backstep + D₀ ≤ z.re ∧
      InnerVertical (A.test i) (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) t.sign t.band z) ∧
      ∃ a ∈ terms, a < 0 ∧ ((q : ℝ) + 1) * Real.exp (-(1 / ((q : ℝ) + 1)) * (A.test i).path.joinCost t.band z.re) <
        ‖((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet [] z‖ := by
    intro q
    have hq := hno q
    unfold ZeroSubtreeChildValueDecayInnerPast at hq
    push_neg at hq
    obtain ⟨i, z, hz, hcut, hv, a, ha, hneg, hlt⟩ := hq
    exact ⟨i, z, ⟨hz, hcut, hv⟩, a, ha, hneg, hlt⟩
  choose i z hz a ha hneg hlt using bad
  obtain ⟨ψ, hψ, K, c, hc, hbound⟩ := along i z hz
  have hreal : Tendsto (fun q => ((ψ q : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  have hlarge : ∀ᶠ q in atTop, max K (1 / c) ≤ ((ψ q : ℕ) : ℝ) := hreal.eventually_ge_atTop _
  obtain ⟨q, hq, hlq⟩ := (hbound.and hlarge).exists
  set N : ℝ := ((ψ q : ℕ) : ℝ) + 1 with hN
  have hNpos : 0 < N := by positivity
  have hKN : K ≤ N := by
    have := (le_max_left K (1 / c)).trans hlq
    linarith
  have hcN : 1 / N ≤ c := by
    have h1 : 1 / c ≤ N := by
      have := (le_max_right K (1 / c)).trans hlq
      linarith
    rw [div_le_iff₀ hNpos]
    rw [div_le_iff₀ hc] at h1
    linarith
  set V : ℝ := (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re with hV
  have hV0 : 0 ≤ V :=
    joinCost_nonneg_of_mem_room _ ((A.test (i (ψ q))).admittedRegion_subset_domain _ _ _ _ (hz (ψ q)).1)
  have hexp : Real.exp (-c * V) ≤ Real.exp (-(1 / N) * V) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hup := hq (a (ψ q)) (ha (ψ q)) (hneg (ψ q))
  have hlow := hlt (ψ q)
  have hchain : K * Real.exp (-c * V) ≤ N * Real.exp (-(1 / N) * V) := by
    calc K * Real.exp (-c * V) ≤ N * Real.exp (-c * V) :=
          mul_le_mul_of_nonneg_right hKN (Real.exp_pos _).le
      _ ≤ N * Real.exp (-(1 / N) * V) := mul_le_mul_of_nonneg_left hexp hNpos.le
  have : N * Real.exp (-(1 / N) * V) <
      ‖((E (i (ψ q))).raw t.sign (PacketLabel.child t.band t.prefixValues (a (ψ q)))).jet [] (z (ψ q))‖ := hlow
  linarith

/-- **The deleted children of one family on the inner part of its fringe, past a distance from the cut.** For a
family with differentiated bounds and a zero-prefix transition before the last band, let certified families run
through every sequence of points at least `D₀` past the cuts and far out (the conclusion of `CertifiedThrough` for
the family, at a distance `Lc` behind the points), and let every zero-leaf chain on them keep the certified tests at
the band, have bounded selected angles there, and have its members' starts and far thresholds passed at the points
`Lc` past the certified anchors and far out. Then one level `q` serves the family with the constant `q + 1` and the
rate `1 / (q + 1)` on its inner part at the angle `1 / (q + 1)` and the weight `q + 1`. -/
theorem zeroSubtreeChildValueDecayInnerPast_of_chain_reads (D : PacketData C)
    (positive : C.tree.array.IsPositive) (paired : ∃ sign, (C.tree.array sign).coeff 0 ≠ 0)
    (successors : PacketSuccessorFamilies D) {R₀ : PacketRequest m n k b} (no_joins : R₀.retainedJoins = ∅)
    (rootItems : ∀ U, PacketRequest.NewItemDomain C R₀
      (firstLeafRootRequest F R₀ (exponentCoordinates m 0)) U → closure R₀.ordinary.larger ⊆ U)
    (fits : ∀ (p : Fin m), p.val + 1 < m → ∀ R' : PacketRequest m n k b,
      R'.ordinary.larger ⊆ R₀.ordinary.larger → ∀ c : ℝ, (c = exponentCoordinates m 0 p ∨
        c ∈ earlierChildSet C p (exponentCoordinates m 0) (exponentCoordinates m 0 p)) →
        ∀ ε (hε : 0 < ε), OrdinaryRoomFits C R' (childRequestAt C R' p (exponentCoordinates m 0) c ε hε) ∧
          BackgroundRoomFits C R' (childRequestAt C R' p (exponentCoordinates m 0) c ε hε))
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) {t : TransitionRequest m} (ht : t ∈ R.transitions)
    (hp : t.band.val + 1 < m) (hzero : t.prefixValues = 0) (D₀ Lc : ℝ)
    (through : ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((A.test (i q)).geometry.room t.sign t.band).domain) →
      (∀ q, 0 ≤ signedHeight t.sign (z q)) →
      (∀ q, signedHeight t.sign (z q) ≤ ((A.test (i q)).geometry.room t.sign t.band).side (z q).re) →
      (∀ᶠ q in atTop, (A.test (i q)).workingAnchor - R.backstep + D₀ ≤ (z q).re) →
      (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
        ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
      ∃ (ψ : ℕ → ℕ) (S : ControlledHistoryFamily D R₀), StrictMono ψ ∧
        D.uniform_forward_anchors.certified R₀ S ∧
        (∃ (K : Blueprint.ComplexPathLiftControl) (H : RateThreshold m) (side : ℝ),
          WithinControls S.family K H side) ∧
        (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) ∧
        (∀ q, (S.family.test q).workingAnchor + Lc ≤ (z (ψ q)).re) ∧
        ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (E (i (ψ q))).lift (S.family.test q) (S.evaluation q)
          t.sign t.band (z (ψ q)))
    (reads : ∀ (S : ControlledHistoryFamily D R₀) (chain : UniformFirstLeafChain D 0 S) (c : ℝ)
      (U : UniformChildUpgrade (chain.node t.band) c),
      (∀ q, ((U.upgrade q).selected.geometry.room t.sign t.band).domain ⊆
          ((S.family.test q).geometry.room t.sign t.band).domain ∧
        ∀ l, ∀ w ∈ ((U.upgrade q).selected.geometry.room t.sign t.band).domain,
          ((U.upgrade q).selected.geometry.determination t.sign t.band).logarithm l w =
            ((S.family.test q).geometry.determination t.sign t.band).logarithm l w) ∧
      (∃ e : ℝ, ∀ q, (U.upgrade q).selected.geometry.epsilon t.band ≤ e) ∧
      ∃ L : ℝ, ∀ q u, (S.family.test q).workingAnchor + Lc ≤ u → L ≤ u →
        (∀ l, L ≤ (S.family.test q).path.rate l u) → (∀ l, L ≤ (S.family.test q).path.referenceLog l u) →
        (∀ l l' : Fin m, l < l' → L ≤ (S.family.test q).path.referenceLog l u -
          (S.family.test q).path.referenceLog l' u) →
        (∀ l l' : Fin m, l < l' → L ≤ (S.family.test q).path.rate l u - (S.family.test q).path.rate l' u) →
        ((chain.node t.band).member q).test.geometry.commonStart < u ∧
          (U.upgrade q).far.threshold.Ready ((chain.node t.band).member q).test.path u) :
    ∃ q : ℕ, ZeroSubtreeChildValueDecayInnerPast A E t (B.transition t ht).truncation.terms
      (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) (leafThreshold B.threshold q) D₀ := by
  classical
  apply zeroSubtreeChildValueDecayInnerPast_of_sequences A E t _ (leafThreshold B.threshold) D₀
  intro i z hz
  have hzB : ∀ q, z q ∈ (A.test (i q)).admittedRegion B.threshold t.sign t.band .fringe := fun q =>
    ⟨(hz q).1.1, (hz q).1.2.1, fun e he => (hz q).1.2.2 e (List.mem_append_left _ he)⟩
  have hlev : ∀ q : ℕ, (fullLevels (m := m) (q : ℝ)).Ready (A.test (i q)).path (z q).re := fun q e he =>
    (hz q).1.2.2 e (List.mem_append_right _ he)
  have hdomA : ∀ q, z q ∈ ((A.test (i q)).geometry.room t.sign t.band).domain := fun q => (hz q).1.1.1
  have hside : ∀ q, signedHeight t.sign (z q) ≤ ((A.test (i q)).geometry.room t.sign t.band).side (z q).re :=
    fun q => (hz q).1.1.2.2
  have h0 : ∀ q, 0 ≤ signedHeight t.sign (z q) := by
    intro q
    have hst : ((A.test (i q)).geometry.room t.sign t.band).start < (z q).re := (hdomA q).1
    have hsmall := ((A.test (i q)).geometry.room t.sign t.band).collar_small (z q).re hst
    have := (hz q).1.1.2.1
    linarith
  have hH' : ∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re := by
    intro H' hgap
    obtain ⟨L₀, hL₀⟩ := exists_comparison_bound H'.comparisons
    have hnat : Tendsto (fun q : ℕ => (q : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [hnat.eventually_ge_atTop L₀] with q hq
    obtain ⟨l1, l2, l3, l4⟩ := fullLevels_ready (hlev q)
    exact ready_of_levels hgap (fun e he => (hL₀ e he).trans hq) l1 l2 l3 l4
  obtain ⟨ψ, S, hψ, hcert, hW, hanch, hLc, hcl⟩ :=
    through i z hdomA h0 hside (Filter.Eventually.of_forall fun q => (hz q).2.1) hH'
  obtain ⟨chain, hU⟩ := exists_zeroLeaf_chain D positive paired successors R₀ S hcert no_joins hanch rootItems fits
  have hpre : prefixCoefficients (exponentCoordinates m 0) t.band = t.prefixValues := by
    rw [hzero, exponentCoordinates_zero_exponent]
    exact funext fun _ => rfl
  let upgrades : ∀ c, c ∈ C.tree.children t.sign t.band t.prefixValues → c < 0 →
      UniformChildUpgrade (chain.node t.band) c := fun c hc hneg =>
    Classical.choice (hU t.band hp t.sign c (by rw [← hzero]; exact hc) hneg)
  have hreal : Tendsto (fun q => ((ψ q : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  have levels4 : ∀ L : ℝ, ∀ᶠ q in atTop,
      (∀ l, L ≤ (A.test (i (ψ q))).path.rate l (z (ψ q)).re) ∧
      (∀ l, L ≤ (A.test (i (ψ q))).path.referenceLog l (z (ψ q)).re) ∧
      (∀ l l' : Fin m, l < l' → L ≤ (A.test (i (ψ q))).path.referenceLog l (z (ψ q)).re -
        (A.test (i (ψ q))).path.referenceLog l' (z (ψ q)).re) ∧
      ∀ l l' : Fin m, l < l' → L ≤ (A.test (i (ψ q))).path.rate l (z (ψ q)).re -
        (A.test (i (ψ q))).path.rate l' (z (ψ q)).re := by
    intro L
    filter_upwards [hreal.eventually_ge_atTop L] with q hq
    obtain ⟨l1, l2, l3, l4⟩ := fullLevels_ready (hlev (ψ q))
    exact ⟨fun l => hq.trans (l1 l), fun l => hq.trans (l2 l), fun l l' h => hq.trans (l3 l l' h),
      fun l l' h => hq.trans (l4 l l' h)⟩
  have farψ : Tendsto (fun q => (z (ψ q)).re) atTop atTop :=
    tendsto_atTop_mono hLc (tendsto_atTop_add_const_right _ Lc S.anchors_far)
  obtain ⟨Kc, Hc, sidec, hWc⟩ := hW
  have bufferUp : ∃ Bf : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ Bf :=
    ⟨Kc.bufferPower, fun q => (hWc.2.2.2.2 q).2.1⟩
  refine childValueDecayAlong_of_chain chain A E t _ i z ψ hψ hp hpre hcl ?_ ?_ upgrades ?_
  · intro q a ha _
    exact ((B.transition t ht).evaluation (i (ψ q))).atom_domains _
      (mem_atoms_transition_child t.sign t.band t.prefixValues _ (Finset.mem_toList.mpr ha)) (hzB (ψ q))
  · exact fun q => joinCost_nonneg_of_mem_room _ (hdomA (ψ q))
  · intro c hc hneg
    obtain ⟨keeps, epsUp, L, hL⟩ := reads S chain c (upgrades c hc hneg)
    have key : ∀ᶠ q in atTop,
        ((chain.node t.band).member q).test.geometry.commonStart < (z (ψ q)).re ∧
        ((upgrades c hc hneg).upgrade q).far.threshold.Ready ((chain.node t.band).member q).test.path
          (z (ψ q)).re := by
      filter_upwards [farψ.eventually_ge_atTop L, levels4 L] with q hu hlv
      obtain ⟨-, -, hrates, hlogs, -⟩ := hcl q
      obtain ⟨v1, v2, v3, v4⟩ := hlv
      exact hL q _ (hLc q) hu (fun l => by rw [hrates l]; exact v1 l) (fun l => by rw [hlogs l]; exact v2 l)
        (fun l l' h => by rw [hlogs l, hlogs l']; exact v3 l l' h)
        (fun l l' h => by rw [hrates l, hrates l']; exact v4 l l' h)
    exact UniformChildUpgrade.placed_eventually chain hp (upgrades c hc hneg) A E i z ψ hψ
      (fun q => hdomA (ψ q)) (fun q => h0 (ψ q)) (fun q => (hz (ψ q)).2.2)
      (fun L => (levels4 L).mono fun q h => ⟨h.1, h.2.1, h.2.2.1⟩) farψ hcl keeps epsUp bufferUp
      (key.mono fun q h => h.1) (key.mono fun q h => h.2)

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.fullLevels
#print axioms Hilbert16.CleanRoom.Cleanup.fullLevels_ready
#print axioms Hilbert16.CleanRoom.Cleanup.ready_of_levels
#print axioms Hilbert16.CleanRoom.Cleanup.exists_comparison_bound
#print axioms Hilbert16.CleanRoom.Cleanup.ZeroSubtreeChildValueDecayInnerPast
#print axioms Hilbert16.CleanRoom.Cleanup.zeroSubtreeChildValueDecayInnerPast_of_sequences
#print axioms Hilbert16.CleanRoom.Cleanup.leafThreshold
#print axioms Hilbert16.CleanRoom.Cleanup.zeroSubtreeChildValueDecayInnerPast_of_chain_reads
