import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.AtlasChildSeries
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.DisplayedFactorTransitionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.BackgroundPositiveRoomJet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.OrdinaryCoefficientRoomZero
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.MonomialFormula
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.Retest.FormalArray
/-! # Terminal factor and background increment transition bounds -/

noncomputable section

open Classical Set Filter
open scoped Topology BigOperators

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem factorsWithin_atlasChildSeries_filter {d : ℕ} (l : Fin m) (α : Space d)
    (children : Finset ℝ) (p : ℝ → Bool) :
    TaylorSeries.FactorsWithin (termFactors (atlasChildTerms l α children))
      (atlasChildSeries l α (children.filter fun a => p a)) := by
  intro q hq f hf
  simp only [atlasChildSeries, List.mem_map, Finset.mem_toList, Finset.mem_filter] at hq
  rcases hq with ⟨a, ⟨ha, _⟩, rfl⟩
  exact mem_termFactors (by simp only [atlasChildTerms, atlasChildSeries, List.map_map,
    List.mem_map, Finset.mem_toList]; exact ⟨a, ha, rfl⟩) hf

theorem factorTerm_value_local {d : ℕ} (v : TermValuation m d) (l : Fin m) (β : Space d) :
    (TaylorTerm.factor l β).value v = v.factor (l, β) := by
  simp [TaylorTerm.value, TaylorTerm.factor, Finset.sum_const_zero]

theorem ordinaryProjection_input_mem {Q : PacketRequest m n k b}
    (T : PacketTest F n b Q) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) :
    ordinaryProjection (T.input z) ∈ Q.ordinary.larger := by
  have hproj : ordinaryProjection (T.input z) = T.ordinary.value z := by
    funext i; simp [ordinaryProjection, ordinaryProjectionCLM, PacketTest.input]
  rw [hproj]; exact (T.room_ordinary_range hz).2
private theorem lifted_value_cast_local {p q : PacketLabel m}
    (g : PacketLabel m → LiftedFunction Tag (n + k)) (h : p = q)
    (r : (g p).Representative) (x : ComplexSpace (n + k)) :
    (g p).value r x = (g q).value (h ▸ r) x := by subst h; rfl
private theorem lifted_mem_cast_local {p q : PacketLabel m}
    (g : PacketLabel m → LiftedFunction Tag (n + k)) (h : p = q)
    (r : (g p).Representative) (x : ComplexSpace (n + k)) :
    x ∈ (g p).domain r ↔ x ∈ (g q).domain (h ▸ r) := by subst h; rfl

private theorem terminal_childTerm_eval_eq (C : PacketCore Tag F n b) (sign : Bool)
    (j : Fin m) (hm : j.val + 1 = m) (l : Fin m) (α : Space j.val) (a : ℝ)
    {Q : PacketRequest m n k b} {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (s : CurrentRoom C sign j) (hs : s.lift = E.lift sign j)
    {W : Set (ComplexSpace (n + k))} {v : PacketAtom C → ComplexSpace (n + k) → ℂ}
    {atoms : List (PacketAtom C)}
    (hatoms : ∀ c ∈ atoms, ∃ r, c.function.tag r = (PacketAtom.evaluation E c).lift ∧
      W ⊆ c.function.domain r ∧ EqOn (v c) (c.function.value r) W)
    (hsub : (PacketFormula.mul (C := C) (.exp (.mul (.constant (-(a : ℂ))) (.exp (.atom (.logarithm sign j j)))))
      (.atom (.backgroundRaw l sign (PacketLabel.child j α a)))).atoms ⊆ atoms)
    {x : ComplexSpace (n + k)} (hxW : x ∈ W) (hxs : x ∈ s.domain)
    (hxC : ordinaryProjection x ∈
      ((C.backgroundAtlas l).coefficient sign (castLeaf (PacketLabel.child j α a) hm)).domain) :
    (PacketFormula.mul (C := C) (.exp (.mul (.constant (-(a : ℂ))) (.exp (.atom (.logarithm sign j j)))))
      (.atom (.backgroundRaw l sign (PacketLabel.child j α a)))).eval v x =
      TaylorSeries.weight (s.scaleValue j x) a *
        (TaylorTerm.factor l (Fin.snoc α a)).value (terminalChildValuation C sign hm x) := by
  obtain ⟨rL, htagL, hdomL, heqL⟩ := hatoms (.logarithm sign j j) (hsub (by simp [PacketFormula.atoms]))
  obtain ⟨rC, _, hdomC, heqC⟩ := hatoms (.backgroundRaw l sign (PacketLabel.child j α a))
    (hsub (by simp [PacketFormula.atoms]))
  have hscale : s.scaleValue j x = Complex.exp (v (.logarithm sign j j) x) := by
    unfold CurrentRoom.scaleValue; congr 1
    exact ((C.logarithm sign j j).overlap (s.logarithm j) rL
      ((s.logarithm_lift j).trans (hs.trans ((E.logarithm_lift sign j j).symm.trans htagL.symm)))
      ⟨((s.mem_domain x).mp hxs).1 j, hdomL hxW⟩).trans (heqL hxW).symm
  let lbl := PacketLabel.child j α a
  have hleaf : lbl = PacketLabel.leaf m (castLeaf lbl hm) := packetLabel_eq_leaf_local lbl hm
  let g := (C.backgroundAtlas l).raw sign
  have hchild : (terminalChildValuation C sign hm x).factor (l, Fin.snoc α a) =
      v (.backgroundRaw l sign lbl) x := by
    rw [heqC hxW]; dsimp [PacketAtom.function]; rw [lifted_value_cast_local g hleaf rC x]
    exact ((C.backgroundAtlas l).terminal_identity sign (castLeaf lbl hm) (hleaf ▸ rC) x
      ((lifted_mem_cast_local g hleaf rC x).mp (hdomC hxW)) hxC).symm
  simp only [PacketFormula.eval, TaylorSeries.weight, factorTerm_value_local, hscale, hchild]; rfl

private theorem backgroundTransition_full_subJetBound_terminal
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b} (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hm : t.band.val + 1 = m) (idx : ι) {z : ℂ} (hz : z ∈ ((A.test idx).geometry.room t.sign t.band).fringe)
    (hBready : (A.test idx).InWindow B.threshold z.re)
    (R_cur : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues))
    (hRdom : (A.test idx).input z ∈ R_cur.domain) (hRlift : R_cur.room.lift = (E idx).lift t.sign t.band)
    (l : Fin m) {word : List (ComplexDerivativeSlot (n + k))} (hword : word ∈ R.derivatives) :
    let M_deep := max 0 t.budget + displayedTransitionDepth C γ t
    let P := displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B t ht l
    SubJetBound (fun x => (C.background t.sign t.band l).value (R_cur.room.background l) x -
        TaylorSeries.value (terminalChildValuation C t.sign hm x) (R_cur.room.scaleValue t.band x)
          (atlasChildSeries l 0 P.truncation.terms))
      ((A.test idx).input z) word
      (B.constant * Real.exp (-M_deep * (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro M_deep P u hu
  have huQ : u ∈ Q.derivatives := h_src.2.2.1 (R.derivatives_sublist word hword u hu)
  obtain ⟨W, v, hW, hzW, hatoms, -, hjet⟩ := (P.evaluation idx).local_formula z ⟨hz, hBready⟩
  let U_ord : Set (ComplexSpace (n + k)) := ordinaryProjection ⁻¹' Q.ordinary.larger
  have hU : IsOpen (W ∩ R_cur.domain ∩ U_ord) :=
    (hW.inter R_cur.domain_open).inter (Q.ordinary.larger_open.preimage (ordinaryProjectionCLM n k).continuous)
  have hxU : (A.test idx).input z ∈ W ∩ R_cur.domain ∩ U_ord :=
    ⟨⟨hzW, hRdom⟩, ordinaryProjection_input_mem (A.test idx) t.sign t.band hz.1⟩
  have hev : (fun x => (C.background t.sign t.band l).value (R_cur.room.background l) x -
      TaylorSeries.value (terminalChildValuation C t.sign hm x) (R_cur.room.scaleValue t.band x)
        (atlasChildSeries l 0 P.truncation.terms)) =ᶠ[𝓝 ((A.test idx).input z)]
      ((PacketFormula.backgroundTransition l t.sign t.band P.truncation.terms.toList).eval v) := by
    filter_upwards [hU.mem_nhds hxU] with x ⟨⟨hxW, hxR⟩, hxO⟩
    obtain ⟨rP, htagP, hdomP, heqP⟩ := hatoms (.background t.sign t.band l)
      (by simp [PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms])
    have hparent : (C.background t.sign t.band l).value (R_cur.room.background l) x = v (.background t.sign t.band l) x :=
      ((C.background t.sign t.band l).overlap (R_cur.room.background l) rP
        ((R_cur.room.background_lift l).trans (hRlift.trans (((E idx).background_lift t.sign t.band l).symm.trans htagP.symm)))
        ⟨((R_cur.room.mem_domain x).mp ((R_cur.mem_domain x).mp hxR).1).2 l, hdomP hxW⟩).trans (heqP hxW).symm
    rw [hparent]
    simp only [PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg, PacketFormula.eval,
      formula_sum_eval, neg_one_mul, ← sub_eq_add_neg, TaylorSeries.value, atlasChildSeries, List.map_map, Function.comp_def]
    refine congrArg (v (.background t.sign t.band l) x - ·) (congrArg List.sum (List.map_congr_left fun a ha => ?_))
    refine (terminal_childTerm_eval_eq C t.sign t.band hm l 0 a (E idx) R_cur.room hRlift hatoms (fun c hc => ?_)
      hxW ((R_cur.mem_domain x).mp hxR).1
      (displayedDeepBackgroundChild_terminal_domain C γ scaleCoeff scaleRep h_src A E B t ht hm l (Finset.mem_toList.mp ha) hxO)).symm
    simp only [PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.atoms, List.nil_append, List.mem_append, List.mem_singleton, formula_sum_atoms, List.mem_map]
    exact Or.inr ⟨_, ⟨a, ha, rfl⟩, hc⟩
  rw [(complexIndependentJet_eventuallyEq hev u).self_of_nhds, ← hjet u]
  exact P.estimate idx u huQ z ⟨hz, hBready⟩

/-- In the terminal case `hm : t.band.val + 1 = m`, each parent factor's deep child series
approximates `(R_cur.valuation x).factor f` up to `B.constant * exp(-M_deep * Re Z)`. -/
theorem factorSeries_deep_subJetBound_terminal
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b} (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hm : t.band.val + 1 = m) (idx : ι) {z : ℂ} (hz : z ∈ ((A.test idx).geometry.room t.sign t.band).fringe)
    (hBready : (A.test idx).InWindow B.threshold z.re)
    (R_cur : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues))
    (hRdom : (A.test idx).input z ∈ R_cur.domain) (hRlift : R_cur.room.lift = (E idx).lift t.sign t.band)
    (f : Fin m × Space t.band.val) (hf : f ∈ termFactors (displayedTerms C γ t.sign t.band t.prefixValues))
    {word : List (ComplexDerivativeSlot (n + k))} (hword : word ∈ R.derivatives) :
    let M_deep := max 0 t.budget + displayedTransitionDepth C γ t
    let K_deep := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    SubJetBound (fun x => (R_cur.valuation x).factor f -
        TaylorSeries.value (terminalChildValuation C t.sign hm x) (R_cur.room.scaleValue t.band x)
          (BandExpansion.factorSeries K_deep f.1 f.2))
      ((A.test idx).input z) word
      (B.constant * Real.exp (-M_deep * (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro M_deep K_deep u hu
  have huQ : u ∈ Q.derivatives := h_src.2.2.1 (R.derivatives_sublist word hword u hu)
  by_cases hα : f.2 ≠ 0
  · let P := displayedDeepFactorAt C γ scaleCoeff scaleRep h_src A E B t ht f.1 f.2 hα hf
    obtain ⟨W, v, hW, hzW, hatoms, -, hjet⟩ := (P.evaluation idx).local_formula z ⟨hz, hBready⟩
    have hser : BandExpansion.factorSeries K_deep f.1 f.2 = atlasChildSeries f.1 f.2 P.truncation.terms := by
      unfold BandExpansion.factorSeries atlasChildSeries; dsimp [K_deep, deepChildren]; rw [dite_eq_left hα, dite_eq_left hf]
    have hkids : K_deep.kids f.1 f.2 = P.truncation.terms := by
      dsimp [K_deep, deepChildren]; rw [dite_eq_left hα, dite_eq_left hf]
    let U_ord : Set (ComplexSpace (n + k)) := ordinaryProjection ⁻¹' Q.ordinary.larger
    have hU : IsOpen (W ∩ R_cur.domain ∩ U_ord) :=
      (hW.inter R_cur.domain_open).inter (Q.ordinary.larger_open.preimage (ordinaryProjectionCLM n k).continuous)
    have hxU : (A.test idx).input z ∈ W ∩ R_cur.domain ∩ U_ord :=
      ⟨⟨hzW, hRdom⟩, ordinaryProjection_input_mem (A.test idx) t.sign t.band hz.1⟩
    have hev : (fun x => (R_cur.valuation x).factor f -
        TaylorSeries.value (terminalChildValuation C t.sign hm x) (R_cur.room.scaleValue t.band x)
          (BandExpansion.factorSeries K_deep f.1 f.2)) =ᶠ[𝓝 ((A.test idx).input z)]
        ((PacketFormula.backgroundLabelTransition f.1 t.sign t.band f.2 P.truncation.terms.toList).eval v) := by
      filter_upwards [hU.mem_nhds hxU] with x ⟨⟨hxW, hxR⟩, hxO⟩
      obtain ⟨rP, htagP, hdomP, heqP⟩ := hatoms (.backgroundRaw f.1 t.sign ⟨t.band.castSucc, f.2⟩)
        (by simp [PacketFormula.backgroundLabelTransition, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms])
      have hparent : (R_cur.valuation x).factor f = v (.backgroundRaw f.1 t.sign ⟨t.band.castSucc, f.2⟩) x := by
        simp only [TaylorRoom.valuation, dite_eq_left hf, TaylorRoom.factorValue]
        exact (((C.backgroundAtlas f.1).raw t.sign ⟨t.band.castSucc, f.2⟩).overlap (R_cur.factor ⟨f, hf⟩) rP
          ((R_cur.factor_lift ⟨f, hf⟩).trans (hRlift.trans (((E idx).backgroundRaw_lift f.1 t.sign t.band f.2).symm.trans htagP.symm)))
          ⟨((R_cur.mem_domain x).mp hxR).2 ⟨f, hf⟩, hdomP hxW⟩).trans (heqP hxW).symm
      rw [hparent, hser]
      simp only [PacketFormula.backgroundLabelTransition, PacketFormula.sub, PacketFormula.neg, PacketFormula.eval,
        formula_sum_eval, neg_one_mul, ← sub_eq_add_neg, TaylorSeries.value, atlasChildSeries, List.map_map, Function.comp_def]
      refine congrArg (v (.backgroundRaw f.1 t.sign ⟨t.band.castSucc, f.2⟩) x - ·) (congrArg List.sum (List.map_congr_left fun a ha => ?_))
      refine (terminal_childTerm_eval_eq C t.sign t.band hm f.1 f.2 a (E idx) R_cur.room hRlift hatoms (fun c hc => ?_)
        hxW ((R_cur.mem_domain x).mp hxR).1
        (displayedDeepFactorChild_terminal_domain C γ scaleCoeff scaleRep h_src A E B t ht hm f hf (hkids ▸ Finset.mem_toList.mp ha) hxO)).symm
      simp only [PacketFormula.backgroundLabelTransition, PacketFormula.sub, PacketFormula.neg,
        PacketFormula.atoms, List.nil_append, List.mem_append, List.mem_singleton, formula_sum_atoms, List.mem_map]
      exact Or.inr ⟨_, ⟨a, ha, rfl⟩, hc⟩
    rw [(complexIndependentJet_eventuallyEq hev u).self_of_nhds, ← hjet u]
    exact P.estimate idx u huQ z ⟨hz, hBready⟩
  · have h0 : f.2 = 0 := not_not.mp hα
    let P := displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B t ht f.1
    have hser : BandExpansion.factorSeries K_deep f.1 f.2 = atlasChildSeries f.1 0 P.truncation.terms := by
      unfold BandExpansion.factorSeries atlasChildSeries; dsimp [K_deep, deepChildren]; rw [dite_eq_right hα, h0]
    have hf0 : (f.1, (0 : Space t.band.val)) ∈ termFactors (displayedTerms C γ t.sign t.band t.prefixValues) := by
      rcases f with ⟨l, α⟩; dsimp at h0 ⊢; subst h0; exact hf
    have hev : (fun x => (R_cur.valuation x).factor f -
        TaylorSeries.value (terminalChildValuation C t.sign hm x) (R_cur.room.scaleValue t.band x)
          (BandExpansion.factorSeries K_deep f.1 f.2)) =ᶠ[𝓝 ((A.test idx).input z)]
        (fun x => (C.background t.sign t.band f.1).value (R_cur.room.background f.1) x -
          TaylorSeries.value (terminalChildValuation C t.sign hm x) (R_cur.room.scaleValue t.band x)
            (atlasChildSeries f.1 0 P.truncation.terms)) := by
      filter_upwards [R_cur.domain_open.mem_nhds hRdom] with x hxR
      have hfac := (congrArg (R_cur.valuation x).factor
        (show f = (f.1, 0) from Prod.ext rfl h0)).trans
        (factor_zero_eq_background_local R_cur R_cur.room rfl f.1 hf0 hxR ((R_cur.mem_domain x).mp hxR).1)
      rw [hfac, hser]
    rw [(complexIndependentJet_eventuallyEq hev u).self_of_nhds]
    exact backgroundTransition_full_subJetBound_terminal C γ scaleCoeff scaleRep h_src A E B t ht hm
      idx hz hBready R_cur hRdom hRlift f.1 hword u hu

private theorem snoc_zero_zero_local {d : ℕ} :
    Fin.snoc (0 : Space d) (0 : ℝ) = (0 : Space (d + 1)) := by
  funext i; refine Fin.lastCases ?_ ?_ i <;> simp

/-- In the terminal case `hm : t.band.val + 1 = m`, each background increment's deep child series
approximates the terminal background difference up to `B.constant * exp(-M_deep * Re Z)`. -/
theorem backgroundIncrement_deep_subJetBound_terminal
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b} (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hm : t.band.val + 1 = m) (idx : ι) {z : ℂ} (hz : z ∈ ((A.test idx).geometry.room t.sign t.band).fringe)
    (hBready : (A.test idx).InWindow B.threshold z.re)
    (R_cur : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues))
    (hRdom : (A.test idx).input z ∈ R_cur.domain) (hRlift : R_cur.room.lift = (E idx).lift t.sign t.band)
    (l : Fin m) {word : List (ComplexDerivativeSlot (n + k))} (hword : word ∈ R.derivatives) :
    let M_deep := max 0 t.budget + displayedTransitionDepth C γ t
    let K_deep := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    SubJetBound (fun x => (C.background t.sign t.band l).value (R_cur.room.background l) x -
        (terminalChildValuation C t.sign hm x).background l -
        TaylorSeries.value (terminalChildValuation C t.sign hm x) (R_cur.room.scaleValue t.band x)
          (BandExpansion.backgroundIncrement K_deep l))
      ((A.test idx).input z) word
      (B.constant * Real.exp (-M_deep * (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro M_deep K_deep u hu
  let P := displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B t ht l
  let U_ord : Set (ComplexSpace (n + k)) := ordinaryProjection ⁻¹' Q.ordinary.larger
  have hU_ord : IsOpen U_ord := Q.ordinary.larger_open.preimage (ordinaryProjectionCLM n k).continuous
  have hx_ord : (A.test idx).input z ∈ U_ord := ordinaryProjection_input_mem (A.test idx) t.sign t.band hz.1
  have hev : (fun x => (C.background t.sign t.band l).value (R_cur.room.background l) x -
      (terminalChildValuation C t.sign hm x).background l -
      TaylorSeries.value (terminalChildValuation C t.sign hm x) (R_cur.room.scaleValue t.band x)
        (BandExpansion.backgroundIncrement K_deep l)) =ᶠ[𝓝 ((A.test idx).input z)]
      (fun x => (C.background t.sign t.band l).value (R_cur.room.background l) x -
        TaylorSeries.value (terminalChildValuation C t.sign hm x) (R_cur.room.scaleValue t.band x)
          (atlasChildSeries l 0 P.truncation.terms)) := by
    filter_upwards [hU_ord.mem_nhds hx_ord] with x hxO
    have hinc : TaylorSeries.value (terminalChildValuation C t.sign hm x)
        (R_cur.room.scaleValue t.band x) (BandExpansion.backgroundIncrement K_deep l) =
        ∑ a ∈ P.truncation.terms.filter (fun a => 0 < a),
          TaylorSeries.weight (R_cur.room.scaleValue t.band x) a *
            (terminalChildValuation C t.sign hm x).factor (l, Fin.snoc 0 a) := by
      have hlist (xs : List ℝ) (f : ℝ → ℂ) : (List.map f (xs.filter (fun a => decide (0 < a)))).sum =
          (List.map (fun a => if 0 < a then f a else 0) xs).sum := by
        induction xs with
        | nil => simp
        | cons a xs ih => by_cases ha : 0 < a <;> simp [ha, ih]
      unfold TaylorSeries.value BandExpansion.backgroundIncrement
      dsimp [K_deep, deepChildren]; rw [dite_eq_right (not_not.mpr rfl)]
      simp only [List.map_map, Function.comp_def, factorTerm_value_local]
      rw [Finset.sum_filter, ← Finset.sum_map_toList]; exact hlist _ _
    have hsum (s : Finset ℝ) : TaylorSeries.value (terminalChildValuation C t.sign hm x)
        (R_cur.room.scaleValue t.band x) (atlasChildSeries l 0 s) =
        ∑ a ∈ s, TaylorSeries.weight (R_cur.room.scaleValue t.band x) a *
          (terminalChildValuation C t.sign hm x).factor (l, Fin.snoc 0 a) := by
      simp only [TaylorSeries.value, atlasChildSeries, List.map_map, Function.comp_def, Finset.sum_map_toList, factorTerm_value_local]
    rw [hinc, hsum]
    by_cases h0 : (0 : ℝ) ∈ P.truncation.terms
    · have hterms : P.truncation.terms = insert 0 (P.truncation.terms.filter fun a => 0 < a) := by
        ext a; simp only [Finset.mem_insert, Finset.mem_filter]
        refine ⟨fun ha => (eq_or_lt_of_le (C.background_nonnegative_children l t.sign t.band a
          ((P.truncation.exact_terms a).mp ha).1)).imp Eq.symm (fun hpos => ⟨ha, hpos⟩),
          fun h => h.elim (fun h => h ▸ h0) And.left⟩
      have hnot0 : (0 : ℝ) ∉ P.truncation.terms.filter (fun a => 0 < a) := by simp
      conv_rhs => rw [hterms, Finset.sum_insert hnot0]
      have h0val : TaylorSeries.weight (R_cur.room.scaleValue t.band x) 0 *
          (terminalChildValuation C t.sign hm x).factor (l, Fin.snoc 0 0) =
          (terminalChildValuation C t.sign hm x).background l := by
        rw [snoc_zero_zero_local]; simp [TaylorSeries.weight, terminalChildValuation]; rfl
      rw [h0val]; ring
    · have hfilter : (P.truncation.terms.filter fun a => 0 < a) = P.truncation.terms := by
        ext a; simp only [Finset.mem_filter]
        exact ⟨And.left, fun ha => ⟨ha, lt_of_le_of_ne
          (C.background_nonnegative_children l t.sign t.band a ((P.truncation.exact_terms a).mp ha).1) (fun h => h0 (h ▸ ha))⟩⟩
      have hbg0 : (terminalChildValuation C t.sign hm x).background l = 0 :=
        ordinaryCoefficient_zero_on_room ((C.backgroundAtlas l).coefficient t.sign 0) Q.ordinary
          (displayedZeroLeaf_terminal_domain C γ scaleCoeff scaleRep h_src t ht l t.sign)
          ((C.backgroundAtlas l).tree.absent_leaf t.sign 0 t.band
            (fun hc => h0 ((P.truncation.exact_terms 0).mpr ⟨hc, P.cutoff_positive⟩))) hxO
      rw [hfilter, hbg0]; ring
  rw [(complexIndependentJet_eventuallyEq hev u).self_of_nhds]
  exact backgroundTransition_full_subJetBound_terminal C γ scaleCoeff scaleRep h_src A E B t ht hm
    idx hz hBready R_cur hRdom hRlift l hword u hu

end Hilbert16.ExponentialMonomial
