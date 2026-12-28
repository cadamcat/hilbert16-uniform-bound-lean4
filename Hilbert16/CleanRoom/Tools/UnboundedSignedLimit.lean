import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.CenterLine
import Hilbert16.CleanRoom.CenterTerms
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JetsNear
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StrictSegment
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.ProjectedAxisLine
import Hilbert16.CleanRoom.Tools.ProjectedCenterZero
import Hilbert16.CleanRoom.Tools.ProjectedDerivativeStore
import Hilbert16.CleanRoom.Tools.ProjectedNormalization
import Hilbert16.CleanRoom.Tools.PromotionDerivativeTracking
import Hilbert16.CleanRoom.Tools.PromotionSignedOriginal
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.UnboundedResponse
import Hilbert16.CleanRoom.Tools.UnboundedVisible
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.VisibleExit
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The signed Taylor limit of a visible center at unbounded ratio

The lower derivatives along the transverse line are bounded by powers of the center
scale, which is negligible against the transverse value. The signed Taylor limit in
the original coordinates then holds along the hits of the response of the center.
Source: `05-elimination.tex:733–743,766–790,818–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n d k : ℕ} (f : PacketFormula d n m k) (z : Fin n)
  {p l : ℕ} {a : ℕ → Space (n+k)}
  {inputs : Fin d → Space (n+k) → ℝ} {scales : Space (n+k) → Space m}

/-- A center bounded by the even power of a smaller scale makes the lower normalized
derivatives vanish. -/
theorem lower_terms_of_center_ratio (multiple : ∀ j, 1 ≤ j → j ≤ p → j ∣ l)
    (pos : 0 < l) {σ ρ : ℕ → ℝ} {K : ℝ} (positive : ∀ a, 0 < ρ a) (nonneg : ∀ a, 0 ≤ σ a)
    (constant : 1 ≤ K) (ratio : Tendsto (fun q => σ q / ρ q) atTop (𝓝 0))
    (bound : ∀ᶠ q in atTop,
      (f.centerSum z p l (p-1)).eval inputs scales (a q) ≤ K * σ q ^ (2*l))
    (i : ℕ) (hi : i < p-1) :
    Tendsto (fun q => ambientJet (List.replicate i (Fin.castAdd k z))
      (f.eval inputs scales) (a q) / ρ q ^ (p-i)) atTop (𝓝 0) :=
  VisibleCenter.smaller_scale (by omega) positive
    (bound.mono fun q h => f.derivative_le_of_center z multiple pos i hi (a q) (nonneg q) constant h) ratio

end Hilbert16.CleanRoom.PacketFormula

namespace Hilbert16.CleanRoom.InductionCases

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Endpoint source} {r l parent : ℕ} {z : Fin Y.n}

private theorem coordinateLine_endpoint {d : ℕ} (j : Fin d) (x y : Space d)
    (same : ∀ i, i ≠ j → x i = y i) : coordinateLine j x 1 (y j - x j) = y := by
  funext i
  by_cases eq : i = j
  · subst i; simp [coordinateLine,smul_eq_mul] <;> ring
  · simp [coordinateLine,smul_eq_mul,Pi.single_eq_of_ne eq,same i eq]

private theorem coordinateLine_mem_segment {d : ℕ} (j : Fin d) (x y : Space d)
    (same : ∀ i, i ≠ j → x i = y i) {t : ℝ} (mem : t ∈ uIcc 0 (y j-x j)) :
    coordinateLine j x 1 t ∈ segment ℝ x y := by
  let h := y j-x j
  change t ∈ uIcc 0 h at mem
  by_cases zero : h = 0
  · have eq : t = 0 := by simpa [zero] using mem
    subst t
    simpa [coordinateLine] using left_mem_segment ℝ x y
  · have bounds : 0 ≤ t/h ∧ t/h ≤ 1 := by
      rcases lt_or_gt_of_ne zero with neg | pos
      · have ho : t ∈ Icc h 0 := by simpa [uIcc_of_ge neg.le] using mem
        exact ⟨div_nonneg_of_nonpos ho.2 neg.le,(div_le_iff_of_neg neg).mpr (by simpa using ho.1)⟩
      · have ho : t ∈ Icc 0 h := by simpa [uIcc_of_le pos.le] using mem
        exact ⟨div_nonneg ho.1 pos.le,(div_le_iff₀ pos).mpr (by simpa using ho.2)⟩
    refine ⟨1-t/h,t/h,sub_nonneg.mpr bounds.2,bounds.1,by ring,?_⟩
    rw [← coordinateLine_endpoint j x y same]
    unfold coordinateLine
    change (1-t/h) • x + (t/h) • (x + h • ((1 : ℝ) • Pi.single j (1:ℝ))) = _
    rw [smul_add,smul_smul,div_mul_cancel₀ _ zero,← add_assoc,← add_smul,sub_add_cancel,one_smul]


/-- The signed Taylor limit along the projected line, with the center bounded by the
even power of a scale negligible against the transverse value. -/
theorem signed_limit_of_projected_line_ratio
    (normalized : Y.NormalizedDirection parent z r) (large : 1 < r)
    (multiple : ∀ i, 1 ≤ i → i ≤ r → i ∣ l) (lpos : 0 < l)
    (s : ℕ → ℕ) (hs : StrictMono s) (x : ℕ → Space (Y.n+Y.k))
    (track : Tracks Y.anchors.point Y.b x s)
    (inside : ∀ᶠ a in atTop, x a ∈ Y.field.core.realDomain)
    (same : ∀ a i, i ≠ Fin.castAdd Y.k z → x a i = Y.anchors.point (s a) i)
    (ρ : NumericalWidth)
    (gap : ∀ a, ambientJet (List.replicate (r-1) (Fin.castAdd Y.k z))
      (Y.slots (Fin.last Y.d)).value (x a) = 0)
    {σ : ℕ → ℝ} {K : ℝ} (nonneg : ∀ a, 0 ≤ σ a) (constant : 1 ≤ K)
    (ratio : Tendsto (fun a => σ a / ρ.value a) atTop (𝓝 0))
    (center : ∀ᶠ a in atTop,
      Y.history.value ((PacketFormula.base (Fin.last Y.d)).centerSum z r l (r-1)) (x a) ≤ K * σ a ^ (2*l))
    (w : ℕ → ℝ) (width : ∀ a, |w a| = ρ.value a)
    (input : ∀ a, derivativeValues Y z r (s a) = w a) :
    ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun a => Y.samples (Fin.last Y.d) (s a) / w a ^ r) atTop (𝓝 c) := by
  let j := Fin.castAdd Y.k z
  let y := Y.anchors.point ∘ s
  let f := (Y.slots (Fin.last Y.d)).value
  let G := fun a t => f (coordinateLine j (x a) 1 t)
  let h := fun a => y a j - x a j
  have atEnd (a : ℕ) : coordinateLine j (x a) 1 (h a) = y a :=
    coordinateLine_endpoint j _ _ (same a)
  have free : ∀ᶠ a in atTop, y a ∈ frozenSlice id x a := by
    apply Eventually.of_forall
    intro a i
    apply (same a _ ?_).symm
    intro eq
    have e := congrArg Fin.val eq
    simp only [Fin.val_natAdd,Fin.val_castAdd] at e
    omega
  have near : Tendsto (fun a => y a-x a) atTop (𝓝 0) := by
    simpa only [y,Function.comp_apply,neg_sub,neg_zero] using (track.tendsto_sub Y.anchors.ordinary_converges).neg
  have small : Tendsto h atTop (𝓝 0) := (continuous_apply j).continuousAt.tendsto.comp near
  obtain ⟨rad,K,hrad,hK,jets⟩ := Y.history.words_near (.base (Fin.last Y.d)) rfl
    (Y.history.positive _) (r+1) 1
  have geometry := track.segment_near inside free near hrad
  have seg : ∀ᶠ a in atTop, ∃ U : Set ℝ, IsOpen U ∧ AnalyticOnNhd ℝ (G a) U ∧
      uIcc 0 (h a) ⊆ U ∧ ∀ t ∈ uIcc 0 (h a), |iteratedDeriv (r+1) (G a) t| ≤ K := by
    filter_upwards [geometry,hs.tendsto_atTop.eventually jets] with a hg hj
    let line := coordinateLine j (x a) 1
    let U := line ⁻¹' (Y.slots (Fin.last Y.d)).core.realDomain
    have lineAn (t : ℝ) : AnalyticAt ℝ line t := by unfold line coordinateLine; fun_prop
    have insideLine (t : ℝ) (ht : t ∈ uIcc 0 (h a)) : line t ∈ (Y.slots (Fin.last Y.d)).core.realDomain := by
      rw [Y.history.slot_domain]
      exact (hg _ (coordinateLine_mem_segment j _ _ (same a) ht)).1
    refine ⟨U, (Y.slots (Fin.last Y.d)).core.realDomain_open.preimage
      (continuous_iff_continuousAt.mpr fun t => (lineAn t).continuousAt),
      fun t ht => ((Y.slots (Fin.last Y.d)).analytic _ ht).comp (lineAn t),insideLine,?_⟩
    intro t ht
    rw [VisibleCenter.line_derivative f j _ _ _ ((Y.slots (Fin.last Y.d)).analytic _ (insideLine t ht))]
    have hb := hg _ (coordinateLine_mem_segment j _ _ (same a) ht)
    exact hj _ (insideLine t ht) hb.2.1 hb.2.2 _ (by simp)
  have atCenter (i : ℕ) : ∀ᶠ a in atTop, iteratedDeriv i (G a) 0 = ambientJet (List.replicate i j) f (x a) := by
    filter_upwards [inside] with a ha
    have raw : coordinateLine j (x a) 1 0 ∈ (Y.slots (Fin.last Y.d)).core.realDomain := by
      rw [Y.history.slot_domain]
      change coordinateLine j (x a) 1 0 ∈ Y.field.core.realDomain
      simpa [coordinateLine] using ha
    simpa only [G,coordinateLine,zero_smul,add_zero] using VisibleCenter.line_derivative f j (x a) 0 i
      ((Y.slots (Fin.last Y.d)).analytic _ raw)
  have atPhysical (i : ℕ) (a : ℕ) : iteratedDeriv i (G a) (h a) = ambientJet (List.replicate i j) f (y a) := by
    calc iteratedDeriv i (G a) (h a) = ambientJet (List.replicate i j) f (coordinateLine j (x a) 1 (h a)) :=
      VisibleCenter.line_derivative f j _ _ _ ((Y.slots (Fin.last Y.d)).analytic _ (by rw [atEnd a,Y.history.slot_domain]; exact Y.anchors.admissible _))
    _ = _ := congrArg (ambientJet (List.replicate i j) f) (atEnd a)
  obtain ⟨_,g,an,coeff,_,top⟩ := normalized
  let gtop := ambientJet (List.replicate r z) g Y.b
  have gne : gtop ≠ 0 := by dsimp [gtop]; rwa [ambientJet_replicate an]
  have gLim := Y.history.derivative_power_tracking (Fin.last Y.d) z g an coeff r track inside
  have readDeriv (i : ℕ) (v : Space (Y.n+Y.k)) :
      Y.history.value ((PacketFormula.deriv z)^[i] (.base (Fin.last Y.d))) v = ambientJet (List.replicate i j) f v := by
    exact congrFun (PacketFormula.eval_iterate_deriv (.base (Fin.last Y.d)) z
      (fun j => (Y.slots j).value) Y.field.scale i) v
  have topLim : Tendsto (fun a => iteratedDeriv r (G a) 0) atTop (𝓝 gtop) := by
    apply gLim.congr'
    filter_upwards [atCenter r] with a ha
    rw [ha,← readDeriv]
  have lowerPositive (i : ℕ) (hi : i < r-1) : Tendsto (fun a => iteratedDeriv i (G a) 0 / ρ.value a ^ (r-i)) atTop (𝓝 0) := by
    have est := PacketFormula.lower_terms_of_center_ratio (.base (Fin.last Y.d)) z multiple lpos ρ.positive nonneg
      constant ratio center i hi
    apply est.congr'
    filter_upwards [atCenter i] with a ha
    rw [ha]
    rfl
  have lower (i : ℕ) (hi : i < r-1) : Tendsto (fun a => iteratedDeriv i (G a) 0 / w a ^ (r-i)) atTop (𝓝 0) := by
    have bound := (lowerPositive i hi).norm
    rw [norm_zero] at bound
    apply squeeze_zero_norm' _ bound
    apply Eventually.of_forall
    intro a
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div,abs_pow,abs_pow,width,abs_of_pos (ρ.positive a)]
  have wNZ (a : ℕ) : w a ≠ 0 := by
    intro zero
    have positive := ρ.positive a
    rw [← width a,zero,abs_zero] at positive
    exact (lt_irrefl _ positive)
  have inputLim : Tendsto (fun a => iteratedDeriv (r-1) (G a) (h a) / w a) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr
    intro a
    rw [atPhysical,← readDeriv]
    change 1 = derivativeValues Y z r (s a) / w a
    rw [input,div_self (wNZ a)]
  obtain ⟨N,hn⟩ := eventually_atTop.mp (inside.and (atCenter (r-1)))
  let v (a : ℕ) := a+N
  have hv : StrictMono v := fun _ _ hab => Nat.add_lt_add_right hab _
  have hitGap (a : ℕ) : iteratedDeriv (r-1) (G (v a)) 0 = 0 :=
    (hn _ (Nat.le_add_left _ _)).2.trans (gap _)
  obtain ⟨limit,_⟩ := VisibleCenter.promotion_exit large (G ∘ v) (h ∘ v) (fun _ => 0) (w ∘ v)
    (hv.tendsto_atTop.eventually seg) hitGap (by simpa only [sub_zero] using small.comp hv.tendsto_atTop)
    (inputLim.comp hv.tendsto_atTop) one_ne_zero gne (topLim.comp hv.tendsto_atTop)
    (fun i hi => (lower i hi).comp hv.tendsto_atTop)
  let c := gtop * (gtop⁻¹ * 1) ^ r / (r.factorial : ℝ)
  refine ⟨c,div_ne_zero (mul_ne_zero gne (pow_ne_zero _ (mul_ne_zero (inv_ne_zero gne) one_ne_zero)))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),?_⟩
  apply (tendsto_add_atTop_iff_nat N).mp
  apply limit.congr
  intro a
  change G (v a) (h (v a)) / w (v a) ^ r = _
  rw [show G (v a) (h (v a)) = f (y (v a)) from congrArg f (atEnd _)]
  rfl

set_option maxHeartbeats 2400000 in
/-- The signed transverse normalization of a visible center at unbounded ratio has a
nonzero limit along the hits of the response of the center: the center is bounded by
the even power of the center scale of the unit, which is negligible against the
transverse value. Source: `05-elimination.tex:818–869`. -/
theorem signed_limit_of_unbounded {origin : RootCertificate P A} {X Z I E : Endpoint origin.prepared}
    {i₀ : Fin (X.d+1)} {r : ℕ} {mode : Mode} {j : Fin (Z.d+1)} {l : ℕ} {clock : ℕ → ℕ}
    {w : ℕ → ℝ} {θ : NumericalWidth} (center : centerCall X i₀ r mode Z j l clock w θ)
    (trans : transverse mode clock w θ) (large : 1 < r)
    (C : Segment Z I E) (hits : C.Hits) (unit : E.UnitAt (C.outputSlot j hits.slots))
    (nzE : ¬ (E.slots (C.outputSlot j hits.slots)).core.tree.array.IsZero)
    (unbounded : UnboundedRatio C hits j l w nzE) :
    ∃ (nz : ¬ (X.slots i₀).core.tree.array.IsZero) (c : ℝ), c ≠ 0 ∧
      Tendsto (fun a => (X.samples i₀ (clock (C.index a)) / X.leadingSize i₀ nz (clock (C.index a))) /
        w (C.index a) ^ r) atTop (𝓝 c) := by
  obtain ⟨_,hs,tick,lpos,multiple,_,raw⟩ := center.1
  let v : ℕ → ℕ := C.index
  have hv : StrictMono v := hits.strict
  apply Reached.elim raw
  intro Y hY
  apply Reached.elim hY
  intro W hW
  apply Reached.elim hW
  intro J hJ
  obtain ⟨z,j₀,a,b,u,start,step,pick,axis,center,dim,ambient,slot,slot',stored,sectionEq,⟨tail,tailEq,only⟩,read⟩ := hJ
  let h := (start.trans step).trans pick
  let s := Y.indexAt Z h ∘ v
  have sStrict : StrictMono s := (Endpoint.indexAt_strictMono h).comp hv
  let x := Y.inputAt Z h ∘ Z.anchors.point ∘ v
  have t := h.tracks_anchors
  have track : Tracks Y.anchors.point Y.b x s :=
    ⟨t.1.comp hv.tendsto_atTop,t.2.1.comp hv.tendsto_atTop,fun ε he => hv.tendsto_atTop.eventually (t.2.2 ε he)⟩
  have inside : ∀ᶠ i in atTop, x i ∈ Y.field.core.realDomain := Eventually.of_forall fun i => h.inside _ (Z.anchors.admissible _)
  obtain ⟨noAdjust,keep⟩ := projected_suffix_keeps b u start step pick stored sectionEq tail tailEq only
  have last : z.val = a := by have := axis.2.2.2.1; omega
  have same (i : ℕ) (j : Fin (Y.n+Y.k)) (ne : j ≠ Fin.castAdd Y.k z) : x i j = Y.anchors.point (s i) j :=
    projected_pullback_off_axis h ambient last noAdjust keep (v i) j ne
  have allInstructions : Z.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[r-1]
        (PacketFormula.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)) ++ [.restrict a] ++ tail := by
    rw [tailEq,sectionEq,stored]
  have sumRead : Z.instructions[Y.instructions.length]? = some (.absorb
      ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))) := by
    rw [allInstructions]
    simp only [List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self,List.singleton_append]
    rfl
  have derivativeRead : Z.instructions[Y.instructions.length+1]? = some (.absorb
      ((PacketFormula.deriv (Fin.last a))^[r-1]
        (PacketFormula.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))) := by
    rw [allInstructions]
    simp only [List.append_assoc,List.getElem?_append_right (by omega : Y.instructions.length ≤ Y.instructions.length+1),Nat.add_sub_cancel_left]
    rfl
  obtain ⟨dslot,idx,zero⟩ := Endpoint.projected_center_derivative_zero b u step pick stored sectionEq
  have gap (i : ℕ) : ambientJet (List.replicate (r-1) (Fin.castAdd Y.k z))
      (Y.slots (Fin.last Y.d)).value (x i) = 0 := by
    have eq := Endpoint.projected_derivative_store h ambient last sumRead derivativeRead dslot idx
      (Z.anchors.point (v i)) (Z.anchors.admissible _)
    exact eq.symm.trans (zero _ (Z.anchors.admissible _))
  let σ := centerScale E (C.outputSlot j hits.slots) nzE l
  obtain ⟨B,hB,unitBound⟩ := unit_center_bound E (C.outputSlot j hits.slots) l lpos unit nzE
  have bound : ∀ᶠ i in atTop, Y.history.value ((PacketFormula.base (Fin.last Y.d)).centerSum z r l (r-1)) (x i)
      ≤ B * σ i ^ (2*l) := by
    filter_upwards [unitBound] with i hi
    have get := h.stored ((PacketFormula.base (Fin.last Y.d)).centerSum z r l (r-1)) sumRead j
      (slot'.trans slot) (Z.anchors.point (v i)) (Z.anchors.admissible _)
    change Z.samples j (v i) = Y.history.value _ (x i) at get
    rw [← get]
    have hit : E.samples (C.outputSlot j hits.slots) i = Z.samples j (v i) := Segment.samples_hit C hits j i
    rw [← hit]
    exact (le_abs_self _).trans hi
  have ratioσ : Tendsto (fun i => σ i / (alongFloor θ v hv).value i) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [unbounded (1/ε) (one_div_pos.mpr hε)] with a ha
    have ha' : 1/ε * σ a < |w (C.index a)| := ha
    have wpos : 0 < |w (C.index a)| := by
      have p := (alongFloor θ v hv).positive a
      change 0 < θ.value (C.index a) at p
      rwa [trans.1 (C.index a)] at p
    change dist (σ a / θ.value (C.index a)) 0 < ε
    rw [trans.1 (C.index a), Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (centerScale_pos E (C.outputSlot j hits.slots) nzE l a).le wpos.le)]
    apply (div_lt_iff₀ wpos).mpr
    have small : σ a / ε < |w (C.index a)| := by simpa [div_eq_mul_inv,mul_comm] using ha'
    exact mul_comm ε _ ▸ (div_lt_iff₀ hε).mp small
  have hInput (i : ℕ) : derivativeValues Y z r (s i) = w (v i) := by
    rw [read (v i)]
    congr 1
    apply Y.history.strict.injective
    calc Y.index (s i) = Z.index (v i) := (congrFun h.index_eq (v i)).symm
      _ = J.index (J.indexAt Z pick (v i)) := congrFun pick.index_eq _
      _ = W.index (W.indexAt J step (J.indexAt Z pick (v i))) := congrFun step.index_eq _
      _ = Y.index (Y.indexAt W start (W.indexAt J step (J.indexAt Z pick (v i)))) := congrFun start.index_eq _
  obtain ⟨c,hc,lim⟩ := signed_limit_of_projected_line_ratio axis.2.2.1 large multiple lpos s sStrict x track inside
    same (alongFloor θ v hv) gap (fun a => (centerScale_pos _ _ _ _ _).le) hB ratioσ bound (w ∘ v)
    (fun i => (trans.1 (v i)).symm) hInput
  let hX := axis.1.trans h
  have sameClock (i : ℕ) : X.indexAt Z hX i = clock i := by
    apply X.history.strict.injective
    exact (congrFun hX.index_eq i).symm.trans (tick i)
  obtain ⟨nz,factor⟩ := axis_factor axis
  have exactFactor (i : ℕ) : X.samples i₀ (clock (v i)) = X.leadingSize i₀ nz (clock (v i)) * Y.samples (Fin.last Y.d) (s i) := by
    have eq := factor (s i)
    have readClock : X.indexAt Y axis.1 (s i) = clock (v i) := by
      apply X.history.strict.injective
      calc X.index (X.indexAt Y axis.1 (s i)) = Y.index (s i) := (congrFun axis.1.index_eq (s i)).symm
        _ = Z.index (v i) := (congrFun h.index_eq (v i)).symm
        _ = X.index (clock (v i)) := tick (v i)
    rwa [readClock] at eq

  refine ⟨nz,c,hc,lim.congr fun i => ?_⟩
  change Y.samples (Fin.last Y.d) (s i) / w (v i)^r =
    (X.samples i₀ (clock (v i)) / X.leadingSize i₀ nz (clock (v i))) / w (v i)^r
  have leadNZ : X.leadingSize i₀ nz (clock (v i)) ≠ 0 := Real.exp_ne_zero _
  rw [exactFactor,mul_div_cancel_left₀ _ leadNZ]


#print axioms PacketFormula.lower_terms_of_center_ratio
#print axioms signed_limit_of_projected_line_ratio
#print axioms signed_limit_of_unbounded

end Hilbert16.CleanRoom.InductionCases
