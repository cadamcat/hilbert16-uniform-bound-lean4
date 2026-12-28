import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.RawParent
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition.LocalIdentity
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition.SameStage
import Hilbert16.MixedLayers.Weighted.Pending.TerminalCoefficient
import Hilbert16.MixedLayers.Weighted.Pending.TerminalValue
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.TransitionDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.InitialPlanUses
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.Retest.FormalArray
/-! # A single presentation for final transition remainders -/

noncomputable section
namespace Hilbert16.MixedLayers
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem finalId_lead_charge_snoc (X : MixedWeightedChart word A) (t : TransitionRequest m)
    (hj : X.lead < t.band) (c : ℝ) :
    X.charge (Fin.snoc t.prefixValues c) = X.charge t.prefixValues := by
  unfold MixedWeightedChart.charge weightedCharge
  have hlt : X.lead.val < t.band.val + 1 := by
    have := Fin.lt_def.mp hj
    omega
  rw [dif_pos hlt, dif_pos (Fin.lt_def.mp hj)]
  congr 1
  have hidx : (⟨X.lead.val, hlt⟩ : Fin (t.band.val + 1)) =
      Fin.castSucc ⟨X.lead.val, Fin.lt_def.mp hj⟩ := Fin.ext rfl
  rw [hidx, Fin.snoc_castSucc]

private theorem finalId_pres_congr (X : MixedWeightedChart word A) {ν₁ ν₂ : ℝ}
    (h₁ : 0 ≤ ν₁) (h₂ : 0 ≤ ν₂) (hν : ν₁ = ν₂) (s : Bool) (p : ℤ) :
    X.pres ν₁ h₁ s p = X.pres ν₂ h₂ s p := by
  subst hν
  exact congrArg (fun h : 0 ≤ ν₁ => X.pres ν₁ h s p) (Subsingleton.elim h₁ h₂)

private theorem finalId_rawPres_congr (X : MixedWeightedChart word A) {ν₁ ν₂ : ℝ}
    (h₁ : 0 ≤ ν₁) (h₂ : 0 ≤ ν₂) (hν : ν₁ = ν₂) (s : Bool) (p : ℤ) :
    X.rawPres ν₁ h₁ s p = X.rawPres ν₂ h₂ s p := by
  subst hν
  exact congrArg (fun h : 0 ≤ ν₁ => X.rawPres ν₁ h s p) (Subsingleton.elim h₁ h₂)


private theorem finalId_extract_band_ordinary {E : FlagChartExtension D} (P : FlagPresentation E)
    (e : Space m) (x y : ComplexSpace (n + k))
    (hxy : complexOrdinaryPart x = complexOrdinaryPart y) :
    P.extract m le_rfl e x = P.extract m le_rfl e y := by
  classical
  have hpt : ∀ u, P.pointAt m u = (fun _ => (0 : ℂ), complexOrdinaryPart u) := by
    intro u
    refine Prod.ext ?_ rfl
    funext s
    rw [FlagPresentation.pointAt]
    exact if_pos (sameStage_flagFirstIndex_lt (P.exponent_positive s))
  have hsh : ∀ u s, P.shifted m s u = P.factor s (complexOrdinaryPart u) := by
    intro u s
    unfold FlagPresentation.shifted flagShiftFrom
    have hsum : (∑ l : Fin m, if m ≤ l.val then
        ((P.exponent s l : ℂ) * flagScales E u l) else 0) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      simp [not_le.mpr l.isLt]
    rw [hsum, neg_zero, Complex.exp_zero, one_mul]
  rw [P.extract_eq_sum m le_rfl e (P.matches_finite m le_rfl e) x,
    P.extract_eq_sum m le_rfl e (P.matches_finite m le_rfl e) y]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [hpt x, hpt y, hxy]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [hsh x, hsh y, hxy]

private theorem finalId_not_absent_child (T : PacketTree m n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) (c : ℝ) (hc : c ∈ T.children sign j α) :
    ¬ labelAbsent T sign (PacketLabel.child j α c) := by
  intro habs
  rcases habs with ⟨i, hi, hmiss⟩
  have hlen : (PacketLabel.child j α c).1.val = j.val + 1 := by
    simp [PacketLabel.child]
  have hval : i.val = j.val := by
    have hi' : i.val + 1 = j.val + 1 := by
      rw [← hlen]
      exact hi
    omega
  have hcoord : (PacketLabel.child j α c).2 ⟨i.val, by omega⟩ = c := by
    have hidx : (⟨i.val, by omega⟩ : Fin (j.val + 1)) = Fin.last j.val := by
      apply Fin.ext
      rw [Fin.val_last]
      exact hval
    simp only [PacketLabel.child, hidx, Fin.snoc_last]
  have hprefix : (fun q : Fin i.val => (PacketLabel.child j α c).2 ⟨q.val, by omega⟩) =
      fun q : Fin i.val => α (Fin.cast hval q) := by
    funext q
    have hpi : (⟨q.val, by omega⟩ : Fin (j.val + 1)) =
        Fin.castSucc (Fin.cast hval q) := by
      apply Fin.ext
      simp [Fin.val_castSucc, Fin.val_cast]
    simp only [PacketLabel.child, hpi, Fin.snoc_castSucc]
  have hmiss' : c ∉ T.children sign i (fun q : Fin i.val => α (Fin.cast hval q)) := by
    intro hbad
    apply hmiss
    rw [hcoord, hprefix]
    exact hbad
  have htransport : c ∈ T.children sign i (fun q : Fin i.val => α (Fin.cast hval q)) := by
    have hmem : c ∈ T.children sign ⟨i.val, Eq.mp (congrArg (fun n => n < m) hval.symm) j.isLt⟩
        (hval.symm ▸ α) := by
      refine Eq.rec (motive := fun v hv => c ∈ T.children sign
          ⟨v, Eq.mp (congrArg (fun n => n < m) hv) j.isLt⟩ (hv ▸ α)) hc hval.symm
    have hidx : (⟨i.val, Eq.mp (congrArg (fun n => n < m) hval.symm) j.isLt⟩ : Fin m) = i :=
      Fin.ext rfl
    have hfun : hval.symm ▸ α = fun q : Fin i.val => α (Fin.cast hval q) := by
      funext q
      revert q
      refine Eq.rec (motive := fun v hv => ∀ q : Fin v,
          (hv ▸ α) q = α (Fin.cast hv.symm q)) ?_ hval.symm
      intro q
      simp [Fin.cast_eq_self]
    have hmemI : c ∈ T.children sign i
        (Eq.mp (congrArg (fun t : Fin m => Space t.val) hidx) (hval.symm ▸ α)) := by
      refine Eq.rec (motive := fun k hk => c ∈ T.children sign k
          (Eq.mp (congrArg (fun t : Fin m => Space t.val) hk) (hval.symm ▸ α))) hmem hidx
    have hcast : Eq.mp (congrArg (fun t : Fin m => Space t.val) hidx) (hval.symm ▸ α) =
        hval.symm ▸ α := by
      have hr : congrArg (fun t : Fin m => Space t.val) hidx =
          (rfl : Space i.val = Space i.val) := Subsingleton.elim _ _
      rw [hr]
      rfl
    rw [hcast, hfun] at hmemI
    exact hmemI
  exact hmiss' htransport

private theorem finalId_terms_children (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (c : ℝ) (hc : c ∈ ((X.plan array R').truncation t ht).terms) :
    ¬ labelAbsent (X.jet array).tree t.sign (PacketLabel.child t.band t.prefixValues c) := by
  have htrunc : (X.plan array R').truncation t ht =
      sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree
        t.sign t.band t.prefixValues t.budget := rfl
  have hex : c ∈ ((X.plan array R').truncation t ht).terms ↔
      c ∈ ((X.jet array).toCore X.nodes_pos).tree.children t.sign t.band t.prefixValues ∧
        c < max 0 t.budget + 1 := by
    rw [htrunc, PrefixTruncation.exact_terms]
    rfl
  exact finalId_not_absent_child _ t.sign t.band t.prefixValues c (hex.mp hc).1


private theorem finalId_extract_heq (X : MixedWeightedChart word A)
    {ν : ℝ} (hν : 0 ≤ ν) {j₁ j₂ : ℕ} (hjeq : j₂ = j₁) (hj₁ : j₁ ≤ m) (hj₂ : j₂ ≤ m)
    (α₁ : Space j₁) (α₂ : Space j₂) (hα' : α₁ = hjeq ▸ α₂) (x : ComplexSpace (n + k)) :
    (X.pres ν hν true (X.finalBin α₁)).extract j₁ hj₁ α₁ x =
      (X.pres ν hν true (X.finalBin α₂)).extract j₂ hj₂ α₂ x := by
  subst hjeq
  subst hα'
  rfl

set_option maxHeartbeats 800000 in
/-- A retained final child agrees with its final-bin extraction on the initial plan room. -/
theorem finalTransition_child_eq (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (harray : array = X.array) (R' : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (hj : X.lead < t.band) (hν : 0 ≤ X.charge t.prefixValues)
    (hb : X.binLimit ≤ t.band.val)
    (c : ℝ) (hc : c ∈ ((X.plan array R').truncation t ht).terms)
    (x : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x ∈ X.planRoom array
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working) :
    X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) x =
      (X.pres (X.charge t.prefixValues) hν true (X.finalBin (Fin.snoc t.prefixValues c))).extract
        (t.band.val + 1) t.band.isLt (Fin.snoc t.prefixValues c) x := by
  classical
  let W0 := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working
  have habs := finalId_terms_children X array R' t ht c hc
  have hcs : X.charge (Fin.snoc t.prefixValues c) = X.charge t.prefixValues :=
    finalId_lead_charge_snoc X t hj c
  have hνc : 0 ≤ X.charge (Fin.snoc t.prefixValues c) := by
    rw [hcs]
    exact hν
  set lab : PacketLabel m := PacketLabel.child t.band t.prefixValues c
  have hlab : lab = ⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ := rfl
  have h0 : lab.1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [hlab] at hv
  by_cases hterm : t.band.val + 1 = m
  · have hlast : lab.1 = Fin.last m := by
      apply Fin.ext
      simp [hlab, hterm, Fin.val_last]
    have hraw : X.rawFun array t.sign lab x =
        (flagCoefficient (((X.jet array).tree.array t.sign).coeff
          (exponentOfCoordinates m (leafExponent lab hlast)))).value (complexOrdinaryPart x) := by
      unfold MixedWeightedChart.rawFun
      rw [if_neg h0, if_neg habs, dif_pos hlast]
    rw [hraw]
    set e : Space m := leafExponent lab hlast
    let P0 := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest
    have hlabW : W0.RequestedMainLabel t.sign lab := by
      have ht0 : t ∈ P0.working.transitions := ht
      have hc0 : c ∈ (P0.truncation t ht0).terms := hc
      exact initialPlan_childRequested ((X.jet array).toCore X.nodes_pos) R' t ht0 c hc0
    have hcoeff := MixedWeightedChart.coefficient_eq_leafValue X array harray W0 t.sign lab hlast hlabW hord
    have hleaf : (flagCoefficient (((X.jet array).tree.array t.sign).coeff
        (exponentOfCoordinates m e))).value (complexOrdinaryPart x) =
        MixedWeightedChart.leafValue X e (complexOrdinaryPart x) := by
      have hsame : leafExponent lab hlast = lab.terminalExponent hlast := by
        funext i
        unfold leafExponent PacketLabel.terminalExponent
        apply congrArg lab.2
        exact Fin.ext rfl
      simp only [e, hsame]
      exact hcoeff.2
    rw [hleaf]
    let eSnoc : Space m := fun i =>
      Fin.snoc (α := fun _ => ℝ) t.prefixValues c
        (⟨i.val, by rw [hterm]; exact i.isLt⟩ : Fin (t.band.val + 1))
    have heqFun : e = eSnoc := by
      funext i
      have h2 : lab.2 = Fin.snoc t.prefixValues c := by
        simp [lab, PacketLabel.child]
      simp only [e, eSnoc, leafExponent]
      rw [h2]
      exact congrArg (Fin.snoc (α := fun _ => ℝ) t.prefixValues c) (Fin.ext rfl)
    have hlt : X.lead.val < m := by
      have := Fin.lt_def.mp hj
      omega
    have hltS : X.lead.val < t.band.val + 1 := by
      have := Fin.lt_def.mp hj
      omega
    have hcoord : e ⟨X.lead.val, hlt⟩ = t.prefixValues ⟨X.lead.val, Fin.lt_def.mp hj⟩ := by
      have happ : e ⟨X.lead.val, hlt⟩ =
          (Fin.snoc (α := fun _ => ℝ) t.prefixValues c) ⟨X.lead.val, hltS⟩ := by
        rw [heqFun]
      rw [happ]
      have hidx : (⟨X.lead.val, hltS⟩ : Fin (t.band.val + 1)) =
          Fin.castSucc ⟨X.lead.val, Fin.lt_def.mp hj⟩ := Fin.ext rfl
      rw [hidx, Fin.snoc_castSucc]
    have hcharge : weightedCharge X.lead X.leadCoeff e = X.charge t.prefixValues := by
      unfold MixedWeightedChart.charge weightedCharge
      rw [dif_pos hlt, dif_pos (Fin.lt_def.mp hj), hcoord]
    change X.charge e = X.charge t.prefixValues at hcharge
    have hνe : 0 ≤ X.charge e := by rw [hcharge]; exact hν
    simp only [MixedWeightedChart.leafValue, dif_pos hνe]
    rw [finalId_pres_congr X hνe hν hcharge true (X.finalBin e), heqFun]
    have hordAppend : complexOrdinaryPart (Fin.append (complexOrdinaryPart x) (0 : ComplexSpace k)) =
        complexOrdinaryPart x := by
      funext i
      simp [complexOrdinaryPart, Fin.append_left]
    rw [finalId_extract_band_ordinary (X.pres _ hν true (X.finalBin eSnoc)) eSnoc
      (Fin.append (complexOrdinaryPart x) (0 : ComplexSpace k)) x hordAppend]
    have hα : eSnoc = hterm ▸ (Fin.snoc (α := fun _ => ℝ) t.prefixValues c) := by
      funext i
      have happ : (hterm ▸ (Fin.snoc (α := fun _ => ℝ) t.prefixValues c)) i =
          (Fin.snoc (α := fun _ => ℝ) t.prefixValues c) (Fin.cast hterm.symm i) := by
        revert i
        refine Eq.rec (motive := fun d (hd : t.band.val + 1 = d) => ∀ i : Fin d,
            (hd ▸ (Fin.snoc (α := fun _ => ℝ) t.prefixValues c)) i =
              (Fin.snoc (α := fun _ => ℝ) t.prefixValues c) (Fin.cast hd.symm i)) ?_ hterm
        intro i
        simp [Fin.cast_eq_self]
      rw [happ]
      simp only [eSnoc]
      apply congrArg (Fin.snoc (α := fun _ => ℝ) t.prefixValues c)
      apply Fin.ext
      simp [Fin.val_cast]
    exact finalId_extract_heq X hν hterm le_rfl t.band.isLt eSnoc
      (Fin.snoc (α := fun _ => ℝ) t.prefixValues c) hα x
  · have hlast : lab.1 ≠ Fin.last m := by
      intro h
      have hv := congrArg Fin.val h
      simp [hlab, Fin.val_last] at hv
      exact hterm hv
    have hle : ¬ (lab.1.val ≤ X.lead.val) := by
      simp only [hlab]
      have := Fin.lt_def.mp hj
      omega
    have hb' : ¬ (lab.1.val < X.binLimit) := by
      simp only [hlab]
      omega
    have hν2 : 0 ≤ X.charge lab.2 := hνc
    unfold MixedWeightedChart.rawFun
    rw [if_neg h0, if_neg habs, dif_neg hlast, if_neg hle, dif_pos hν2, if_neg hb']
    change (X.rawPres _ hνc true (X.finalBin (Fin.snoc t.prefixValues c))).extract
        (t.band.val + 1) t.band.isLt (Fin.snoc t.prefixValues c) x = _
    rw [finalId_rawPres_congr X hνc hν hcs true (X.finalBin (Fin.snoc t.prefixValues c))]
    rfl

end Hilbert16.MixedLayers
