import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.PromotedFloor
import Hilbert16.CleanRoom.Tools.RetainedSequenceRebase
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.FlagOperations
/-! Carry the added ordinary arguments and their analytic row germs
back to the earlier chart on the rebased scale sequence.
Source: `02-flags.tex:120–158`, `04-calculus.tex:1121–1135`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences
open scoped Topology

variable {m k n n' : ℕ} {F : FlagSignature m k} {O : OrdinaryFlag F n}
  (S : FlagSaturation O)

/-- The extra ordinary prefix converges to zero, independently of
what later ordinary substitutions have done to the retained block. -/
theorem additions_converge
    (retained : ∀ i, (S.retainedOrdinary i).val = (S.ordinaryCount - n) + i.val)
    (centered : ∀ j, j ∉ range S.retainedOrdinary → S.flag.ordinaryLimit j = 0) :
    Tendsto (fun q => additions S (S.flag.ordinary q)) atTop (𝓝 0) := by
  have zero : additions S S.flag.ordinaryLimit = 0 := by
    funext j
    rw [additions_apply]
    apply centered
    rintro ⟨i,eq⟩
    have base := retained i
    rw [eq, Fin.val_castLE] at base
    omega
  exact zero ▸ ((additions S).continuous.tendsto _).comp S.flag.ordinary_converges

/-- The analytic row tests of the active insertion fix functions of
only its added ordinary prefix, on one common tail. -/
theorem Rows.functions (rows : Rows S (fun _ _ => True)) :
    ∃ f : Fin S.scaleCount → Space (S.ordinaryCount - n) → ℝ,
      (∀ i, AnalyticAt ℝ (f i) 0) ∧
      (∀ i, i ∉ range S.oldNode → i ∉ range S.signature.freeNode →
        ∀ᶠ u in 𝓝 S.flag.ordinaryLimit, ∀ z, Fin.append u z ∈ S.flag.chart →
          S.flag.backgroundValue i (Fin.append u z) = f i (additions S u)) ∧
      ∀ᶠ a in atTop, ∀ i, i ∉ range S.oldNode → i ∉ range S.signature.freeNode →
        S.flag.sequence.background a i = f i (additions S (S.flag.ordinary a)) := by
  classical
  choose! f an eq test using rows
  let g (i : Fin S.scaleCount) :=
    if i ∉ range S.oldNode ∧ i ∉ range S.signature.freeNode then f i else fun _ => 0
  have gEq (i : Fin S.scaleCount) (hi : i ∉ range S.oldNode) (hj : i ∉ range S.signature.freeNode) :
      g i = f i := if_pos ⟨hi,hj⟩
  refine ⟨g,?_ ,fun i hi hj => by rw [gEq i hi hj]; exact eq i hi hj,?_⟩
  · intro i
    unfold g
    split
    · rename_i h; exact an i h.1 h.2
    · exact analyticAt_const
  · apply eventually_all.mpr
    intro i
    by_cases hi : i ∉ range S.oldNode
    · by_cases hj : i ∉ range S.signature.freeNode
      · filter_upwards [S.flag.ordinary_converges.eventually (eq i hi hj)] with a read _ _
        rw [gEq i hi hj, S.flag.background_identity a i hj]
        exact read _ (S.flag.selected_inside a)
      · exact Eventually.of_forall fun _ _ h => (hj h).elim
    · exact Eventually.of_forall fun _ h _ => (hi h).elim

/-- A primitive ordinary chart over a rebased sequence, using the
same added ordinary prefix and analytic row functions. -/
theorem rebase_ordinary (O' : OrdinaryFlag F n') (free : Fin k ↪o Fin S.freeCount)
    (preserve : ∀ i, S.oldNode (F.freeNode i) = S.signature.freeNode (free i))
    (retained : ∀ i, (S.retainedOrdinary i).val = (S.ordinaryCount - n) + i.val)
    (centered : ∀ j, j ∉ range S.retainedOrdinary → S.flag.ordinaryLimit j = 0)
    (rows : Rows S (fun _ _ => True))
    (s clock : ℕ → ℕ) (hs : StrictMono s) (hc : StrictMono clock)
    (Q : FlagSequence S.signature) (sat : Saturated Q)
    (oldScale : ∀ a i, Q.scale a (S.oldNode i) = O'.sequence.scale (clock (s a)) i)
    (oldBg : ∀ a i, Q.background a (S.oldNode i) = O'.sequence.background (clock (s a)) i)
    (newFree : ∀ a j, j ∉ range free → Q.scale a (S.signature.freeNode j) =
      S.flag.sequence.scale (s a) (S.signature.freeNode j))
    (newBg : ∀ a j, j ∉ range S.oldNode → Q.background a j = S.flag.sequence.background (s a) j) :
    ∃ (t : ℕ → ℕ) (W : FlagSaturation O') (g : Fin k ↪o Fin W.freeCount)
      (size : W.ordinaryCount = (S.ordinaryCount - n) + n'),
      StrictMono t ∧
      W.scaleCount = S.scaleCount ∧ W.freeCount = S.freeCount ∧ HEq W.signature S.signature ∧
      HEq W.oldNode S.oldNode ∧ HEq g free ∧ W.subsequence = clock ∘ s ∘ t ∧ eligible W g ∧
      (∀ a (j : Fin W.ordinaryCount) (l : Fin S.ordinaryCount),
        j.val = l.val → j.val < S.ordinaryCount - n → W.flag.ordinary a j = S.flag.ordinary (s (t a)) l) ∧
      (∀ a (j : Fin W.freeCount) (l : Fin S.freeCount), j.val = l.val → l ∉ range free →
        W.flag.sequence.scale a (W.signature.freeNode j) = S.flag.sequence.scale (s (t a)) (S.signature.freeNode l)) ∧
      (∀ (i : Fin S.scaleCount), i ∉ range S.oldNode → i ∉ range S.signature.freeNode →
        ∃ f : Space (S.ordinaryCount - n) → ℝ, AnalyticAt ℝ f 0 ∧
          (∀ᶠ u in 𝓝 S.flag.ordinaryLimit, ∀ z, Fin.append u z ∈ S.flag.chart →
            S.flag.backgroundValue i (Fin.append u z) = f (additions S u)) ∧
          ∀ j : Fin W.scaleCount, j.val = i.val → ∀ᶠ u in 𝓝 W.flag.ordinaryLimit, ∀ z,
            Fin.append u z ∈ W.flag.chart → W.flag.backgroundValue j (Fin.append u z) =
              f (fun l : Fin (S.ordinaryCount - n) => u ⟨l.val,by omega⟩)) := by
  classical
  let L := S.ordinaryCount - n
  obtain ⟨f,an,eq,seq⟩ := Rows.functions S rows
  let aOrd (q : ℕ) := additions S (S.flag.ordinary (s q))
  have conv : Tendsto aOrd atTop (𝓝 0) := (additions_converge S retained centered).comp hs.tendsto_atTop
  have ev : ∀ᶠ x in 𝓝 (0 : Space L), ∀ i, AnalyticAt ℝ (f i) x := eventually_all.mpr fun i => (an i).eventually_analyticAt
  obtain ⟨r,hr,room⟩ := Metric.mem_nhds_iff.mp ev
  have late_bg : ∀ᶠ q in atTop, ∀ i, i ∉ range S.oldNode → i ∉ range S.signature.freeNode →
      Q.background q i = f i (aOrd q) := by
    filter_upwards [hs.tendsto_atTop.eventually seq] with q h i hi hj
    exact (newBg q i hi).trans (h i hi hj)
  obtain ⟨N,tail⟩ := eventually_atTop.mp (late_bg.and (conv.eventually (Metric.ball_mem_nhds _ hr)))
  let t (a : ℕ) := a + N
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  let Wsequence := Q.reindex t ht
  let ord (a : ℕ) : Space (L + n') := Fin.append (aOrd (t a)) (O'.ordinary (clock (s (t a))))
  let limit : Space (L + n') := Fin.append 0 O'.ordinaryLimit
  let keep : Fin n' ↪ Fin (L + n') := ⟨Fin.natAdd L,by intro i j h; apply Fin.ext; simpa using congrArg Fin.val h⟩
  let proj := coordinatePullback keep S.oldNode
  let pref := coordinateSelector (𝕜 := ℝ) (fun j : Fin L => Fin.castAdd S.scaleCount (Fin.castAdd n' j))
  let chart := proj ⁻¹' O'.chart ∩ pref ⁻¹' ball 0 r
  have projection (a : ℕ) : proj (Fin.append (ord a) (Wsequence.scale a)) =
      Fin.append (O'.ordinary (clock (s (t a)))) (O'.sequence.scale (clock (s (t a)))) := by
    rw [show proj = coordinatePullback keep S.oldNode from rfl,coordinatePullback_append]
    congr 1
    · funext i; exact Fin.append_right _ _ _
    · funext i; exact oldScale (t a) i
  have prefEq (x : Space (L+n')) (z : Space S.scaleCount) :
      pref (Fin.append x z) = fun j => x (Fin.castAdd n' j) := by
    funext j
    exact Fin.append_left _ _ _
  have prefOrd (a : ℕ) : pref (Fin.append (ord a) (Wsequence.scale a)) = aOrd (t a) := by
    rw [prefEq]
    funext j
    exact Fin.append_left _ _ _
  let Wflag : OrdinaryFlag S.signature (L+n') := {
    sequence := Wsequence
    ordinary := ord
    ordinaryLimit := limit
    ordinary_converges := by
      apply tendsto_pi_nhds.mpr
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [ord,limit,Fin.append_left,Function.comp_def] using tendsto_pi_nhds.mp (conv.comp ht.tendsto_atTop) j
      · simpa only [ord,limit,Fin.append_right,Function.comp_def] using tendsto_pi_nhds.mp
          (O'.ordinary_converges.comp (hc.comp (hs.comp ht)).tendsto_atTop) j
    chart := chart
    chart_open := (O'.chart_open.preimage proj.continuous).inter (isOpen_ball.preimage pref.continuous)
    selected_inside := by
      intro a
      refine ⟨?_,?_⟩
      · change proj _ ∈ O'.chart; rw [projection]; exact O'.selected_inside _
      · change pref _ ∈ ball 0 r; rw [prefOrd]; exact (tail _ (Nat.le_add_left _ _)).2
    backgroundValue := fun i x => if h : i ∈ range S.oldNode then O'.backgroundValue h.choose (proj x) else f i (pref x)
    background_analytic := by
      intro i x hx
      split
      · exact (O'.background_analytic _ (proj x) hx.1).comp (proj.analyticAt x)
      · exact (room hx.2 i).comp (pref.analyticAt x)
    background_identity := by
      intro a i dep
      split
      · rename_i h
        have oldDep : h.choose ∉ range F.freeNode := by
          rintro ⟨j,hj⟩
          apply dep
          exact ⟨free j,by rw [← preserve, hj, h.choose_spec]⟩
        rw [projection, ← O'.background_identity _ _ oldDep]
        exact (congrArg (Q.background (t a)) h.choose_spec.symm).trans (oldBg _ _)
      · rename_i h
        rw [prefOrd]
        exact (tail _ (Nat.le_add_left _ _)).1 i h dep }
  let W : FlagSaturation O' := {
    scaleCount := S.scaleCount
    freeCount := S.freeCount
    ordinaryCount := L+n'
    signature := S.signature
    flag := Wflag
    subsequence := clock ∘ s ∘ t
    strictMono := hc.comp (hs.comp ht)
    oldNode := S.oldNode
    old_scale := fun a i => oldScale (t a) i
    old_dependent := S.old_dependent
    old_background := fun a i _ => oldBg (t a) i
    old_coefficient := S.old_coefficient
    no_new_old_terms := S.no_new_old_terms
    saturated := sat.reindex t ht
    retainedOrdinary := keep
    retained_values := fun a i => Fin.append_right _ _ _ }
  have bgEq (i : Fin S.scaleCount) (hi : i ∉ range S.oldNode) (x : Space (L+n')) (z : Space S.scaleCount) :
      W.flag.backgroundValue i (Fin.append x z) = f i (fun j => x (Fin.castAdd n' j)) := by
    change (if h : i ∈ range S.oldNode then O'.backgroundValue h.choose (proj (Fin.append x z)) else f i (pref (Fin.append x z))) = _
    rw [dite_eq_right hi,prefEq]
  let π := coordinateSelector (𝕜 := ℝ) (Fin.castAdd n' : Fin L → Fin (L+n'))
  have πzero : π limit = 0 := by funext j; exact Fin.append_left _ _ _
  have bgOrd : W.OrdinaryAddedBackgrounds := by
    refine ⟨π ⁻¹' ball 0 r,isOpen_ball.preimage π.continuous,?_,?_⟩
    · change π limit ∈ ball 0 r; rw [πzero]; exact mem_ball_self hr
    · intro i hi hj
      refine ⟨f i ∘ π,fun x hx => (room hx i).comp (π.analyticAt x),?_⟩
      intro y _ _
      have e : y = Fin.append (fun j => y (Fin.castAdd S.scaleCount j)) (fun j => y (Fin.natAdd (L+n') j)) :=
        Fin.append_castAdd_natAdd.symm
      nth_rw 1 [e]
      exact bgEq i hi _ _
  have cnt : W.ordinaryCount - n' = L := by change L + n' - n' = L; omega
  have rowData : Rows W (fun _ _ => True) := by
    intro i hi hj
    let castPrefix := coordinateSelector (𝕜 := ℝ) (Fin.cast cnt.symm : Fin L → Fin (W.ordinaryCount - n'))
    refine ⟨f i ∘ castPrefix,?_,Eventually.of_forall fun x z _ => ?_,trivial⟩
    · have hzero : castPrefix 0 = 0 := map_zero _
      have ha : AnalyticAt ℝ (f i) (castPrefix 0) := by rw [hzero]; exact an i
      exact ha.comp (castPrefix.analyticAt 0)
    · rw [bgEq i hi]
      rfl
  have eligibleW : eligible W free := by
    refine ⟨preserve,bgOrd,fun i => ?_,fun j h => ?_,rowData⟩
    · change L + i.val = W.ordinaryCount - n' + i.val
      rw [cnt]
    · change limit j = 0
      refine Fin.addCases (fun i _ => Fin.append_left _ _ _) (fun i h => (h ⟨i,rfl⟩).elim) j h
  refine ⟨t,W,free,rfl,ht,rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl,rfl,eligibleW,?_,?_,?_⟩
  · intro a j l same small
    have e : j = Fin.castAdd n' ⟨j.val,small⟩ := Fin.ext rfl
    rw [e]
    change ord a (Fin.castAdd n' ⟨j.val,small⟩) = _
    simp only [ord,Fin.append_left]
    change additions S _ _ = _
    rw [additions_apply]
    congr 1
    exact Fin.ext same
  · intro a j l same fresh
    have e : j = l := Fin.ext same
    rw [e]
    exact newFree (t a) l fresh
  · intro i hi hj
    refine ⟨f i,an i,eq i hi hj,?_⟩
    intro j value
    have e : j = i := Fin.ext value
    rw [e]
    exact Eventually.of_forall fun u z _ => bgEq i hi u z

#print axioms additions_converge
#print axioms Rows.functions
#print axioms rebase_ordinary

end Hilbert16.CleanRoom.FloorPlan
