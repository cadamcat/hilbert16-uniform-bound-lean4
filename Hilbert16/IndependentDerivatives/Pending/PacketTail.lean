import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Basic
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.Pending.OpenTailRequestedFloor
import Hilbert16.OwningSymbols.Pending.TailBoundsRestrict
import Hilbert16.OwningSymbols.Pending.TailRequestedFloor
import Hilbert16.OwningSymbols.Pending.TailRequestedItemFits
import Hilbert16.OwningSymbols.Pending.TailRequestedMono
import Hilbert16.OwningSymbols.Pending.TailRequestedShape
import Hilbert16.OwningSymbols.TailDemandWords
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.TailWindow
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The packet as a tail at its root

Source: 03-separation.tex:91–205; 04-calculus.tex:95–127,356–402.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

open Set Filter Classical
open scoped Topology

private theorem packetTail_scale_re_positive {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j i : Fin m} {z : ℂ}
    (hji : j ≤ i) (hz : z ∈ (G.room sign j).domain) :
    0 < ((G.determination sign j).scale i z).re := by
  have href := G.reference_positive sign j i z.re hz.1
  have hpositive : 0 < P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact hpositive.trans_le (G.retained_buffer sign j i z hji hz)

private theorem packetTail_exceptional_nonnegative {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (i : Fin m) : 0 ≤ P.exceptional i := by
  cases h : P.uncappedAnchor i with
  | none => simp only [FreePath.exceptional, h]; norm_num
  | some x =>
    simp only [FreePath.exceptional, h]
    change 0 ≤ Real.log (2 + x)
    apply Real.log_nonneg
    have hx := P.uncapped_positive i x h
    linarith

private theorem packetTail_entering_nonnegative {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · exact packetTail_exceptional_nonnegative _ _
  · exact le_rfl

private theorem packetRaw_local_formula (C : PacketCore Tag F n b) (sign : Bool)
    (α : PacketLabel m) :
    LocalPacketFormula C (C.raw sign α) (.atom (.raw sign α)) where
  local_formula := by
    intro r x hx
    refine ⟨(C.raw sign α).domain r, fun _ => (C.raw sign α).value r,
      (C.raw sign α).domain_open r, hx, subset_rfl, ?_, ?_, ?_⟩
    · intro a ha
      simp only [PacketFormula.atoms, List.mem_singleton] at ha
      subst ha
      exact ⟨r, rfl, subset_rfl, fun _ _ => rfl⟩
    · intro _ _
      simp [PacketFormula.RegularAt]
    · intro _ _
      simp [PacketFormula.eval]

private theorem packetTail_refines_self (hm : 0 < m) (R : PacketRequest m n k b) :
    (tailRequested (⟨0, hm⟩ : Fin m) 0 R).Refines (tailRequested ⟨0, hm⟩ 0 R) :=
  ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h,
    subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩

private theorem packetTail_loose (hm : 0 < m) (R : PacketRequest m n k b) :
    RequestControlsLoose (tailRequested (⟨0, hm⟩ : Fin m) 0 R) R where
  retainedJoins := rfl
  derivatives := subset_rfl
  minimumSideWeight := rfl
  maximumJoinEpsilon := rfl
  normalizations := rfl
  jetOrder := le_rfl
  taylorOrder := le_rfl
  backstep := rfl
  angularBufferPowers := rfl
  safeIntervalLength := rfl
  collarWindowConstant := rfl

private theorem packetTail_growthExtension {hm : 0 < m} {L R : PacketRequest m n k b}
    (h : L.GrowthExtension R) :
    (tailRequested (⟨0, hm⟩ : Fin m) 0 L).GrowthExtension (tailRequested ⟨0, hm⟩ 0 R) := by
  rcases h.refines with
    ⟨hlab, hjoin, hder, huse, hside, heps, htr, hnorm, hjet, htay, hback, hsm, hlg⟩
  exact {
    refines := ⟨Finset.union_subset_union hlab subset_rfl, hjoin, hder, huse, hside, heps, htr,
      hnorm, hjet, htay, hback, hsm, hlg⟩
    retainedJoins := h.retainedJoins
    derivatives := h.derivatives
    maximumJoinEpsilon := h.maximumJoinEpsilon
    normalizations := h.normalizations
    jetOrder := h.jetOrder
    taylorOrder := h.taylorOrder
    backstep := h.backstep
    angularBufferPowers := h.angularBufferPowers
    safeIntervalLength := h.safeIntervalLength
    collarWindowConstant := h.collarWindowConstant }

private def packetTailEval {C : PacketCore Tag F n b} {hm : 0 < m}
    {R W : PacketRequest m n k b}
    (hW : (tailRequested (⟨0, hm⟩ : Fin m) 0 R).Refines W)
    {T : PacketTest F n b W} (E : PacketEvaluation C T) :
    TailEvalOn (tailRequested ⟨0, hm⟩ 0 R) C.toPacketAtlas E where
  room := T.tailRoom_of_backstep hW.2.2.2.2.2.2.2.2.2.2.1
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  domain := E.domain
  domain_open := E.domain_open
  raw := E.raw
  lift := E.raw_lift
  terminal_lift := E.raw_terminal_lift
  requested := fun sign j α hmem _ hz => E.requested_band sign j α (hW.1 hmem)
    ⟨T.ownerRegion_onTail_subset (T.tailRoom_of_backstep (S := tailRequested ⟨0, hm⟩ 0 R)
      hW.2.2.2.2.2.2.2.2.2.2.1) sign j .band hz.1,
      (sub_le_sub_left hW.2.2.2.2.2.2.2.2.2.2.1 _).trans hz.2.1, hz.2.2⟩
  domain_uses := fun u hu hnone hguard => by
    have h := E.requested_domains u (hW.2.2.2.1 u hu)
    simp only [hnone] at h
    intro z hz
    exact h hguard ⟨T.ownerRegion_onTail_subset (T.tailRoom_of_backstep (S := tailRequested ⟨0, hm⟩ 0 R)
      hW.2.2.2.2.2.2.2.2.2.2.1) _ _ _ hz.1,
      (sub_le_sub_left hW.2.2.2.2.2.2.2.2.2.2.1 _).trans hz.2.1, hz.2.2⟩

private theorem packetTailEval_raw {C : PacketCore Tag F n b} {hm : 0 < m}
    {R W : PacketRequest m n k b}
    (hW : (tailRequested (⟨0, hm⟩ : Fin m) 0 R).Refines W)
    {T : PacketTest F n b W} (E : PacketEvaluation C T) (sign : Bool) (α : PacketLabel m) :
    (packetTailEval hW E).raw sign α = E.raw sign α := rfl

private theorem packetTail_growthOfBase {C : PacketCore Tag F n b} {hm : 0 < m}
    {R L W : PacketRequest m n k b}
    (hW : (tailRequested (⟨0, hm⟩ : Fin m) 0 R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (K : ℝ)
    (hK : PacketLabelGrowth A E (tailRequested ⟨0, hm⟩ 0 L) K) :
    TailLabelGrowth L (tailRequested ⟨0, hm⟩ 0 R) C.toPacketAtlas A
      (fun a => packetTailEval hW (E a)) |K| := by
  rcases hK with ⟨H, hH, g⟩
  have orig (i : ι) := (A.test i).ownerRegion_onTail_subset (packetTailEval hW (E i)).room
  refine ⟨H, hH, ?_, ?_⟩
  · intro i sign j α word hword z hz
    have hg := g.raw_growth i sign j α word hword z
      ⟨⟨orig i sign j .band hz.1.1, (sub_le_sub_left hW.2.2.2.2.2.2.2.2.2.2.1 _).trans hz.1.2.1, hz.1.2.2⟩,
        tail_demand_inclusion (T := A.test i) (S' := L) (S := tailRequested ⟨0, hm⟩ 0 L)
          Finset.subset_union_left (fun _ h => h) (PacketTest.mainDemandAt_mono (orig i) hz.2)⟩
    have hzdom : z ∈ ((A.test i).geometry.room sign j).domain := (orig i sign j .band hz.1.1).1
    have hscale := packetTail_scale_re_positive (A.test i).geometry le_rfl hzdom
    have hexc := packetTail_entering_nonnegative (A.test i).path j
    exact hg.trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_abs_self K) hscale.le)
      (mul_le_mul_of_nonneg_right (le_abs_self K) hexc))
  · intro i sign j α word hword z hz used
    have hg := g.side_growth i sign j α word hword z
      ⟨orig i sign j .fringe hz.1, (sub_le_sub_left hW.2.2.2.2.2.2.2.2.2.2.1 _).trans hz.2.1, hz.2.2⟩
      (tail_demand_inclusion (T := A.test i) (S' := L) (S := tailRequested ⟨0, hm⟩ 0 L)
        Finset.subset_union_left (fun _ h => h) used)
    have hzdom : z ∈ ((A.test i).geometry.room sign j).domain := (orig i sign j .fringe hz.1).1
    have hscale := packetTail_scale_re_positive (A.test i).geometry le_rfl hzdom
    exact hg.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hscale.le)

private theorem packetTail_jet_eventuallyEq {d : ℕ} {f g : ComplexSpace d → ℂ}
    {x : ComplexSpace d} (h : f =ᶠ[𝓝 x] g) (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word f =ᶠ[𝓝 x] complexIndependentJet word g := by
  induction word with
  | nil => exact h
  | cons _ rest ih =>
      filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
      simp only [complexIndependentJet, hy]

private theorem packetTail_jet_eqOn {d : ℕ} {f g : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hfg : EqOn f g U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word f x = complexIndependentJet word g x :=
  (packetTail_jet_eventuallyEq (by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hfg hy) word).self_of_nhds

private theorem packetTail_eval_sum {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (fs : List (PacketFormula C))
    (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun f => f.eval v x).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change f.eval v x + (PacketFormula.sum fs).eval v x = f.eval v x + _
    rw [ih]
    rfl

private theorem packetTail_atoms_sum {C : PacketCore Tag F n b}
    (fs : List (PacketFormula C)) :
    (PacketFormula.sum fs).atoms = fs.flatMap PacketFormula.atoms := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms, List.flatMap_cons]
    rw [← PacketFormula.sum, ih]

private def packetTail_childTerm {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (t : ℝ) : PacketFormula C :=
  PacketFormula.mul
    (PacketFormula.exp (PacketFormula.mul (PacketFormula.constant (-(t : ℂ)))
      (PacketFormula.exp (PacketFormula.atom (PacketAtom.logarithm sign j j)))))
    (PacketFormula.atom (PacketAtom.raw sign (PacketLabel.child j α t)))

private theorem packetTail_transition_eq {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) :
    PacketFormula.transition sign j α terms =
      PacketFormula.sub (PacketFormula.atom (PacketAtom.raw sign ⟨j.castSucc, α⟩))
        (PacketFormula.sum (terms.map (packetTail_childTerm (C := C) sign j α))) := rfl

private theorem packetTail_mem_atoms_parent {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) :
    PacketAtom.raw (C := C) sign ⟨j.castSucc, α⟩ ∈
      (PacketFormula.transition sign j α terms).atoms := by
  simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]

private theorem packetTail_mem_atoms_child {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) {a : ℝ} (ha : a ∈ terms) :
    PacketAtom.raw (C := C) sign (PacketLabel.child j α a) ∈
      (PacketFormula.transition sign j α terms).atoms := by
  rw [packetTail_transition_eq]
  simp only [PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms, List.nil_append]
  rw [packetTail_atoms_sum]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩)
  simp [packetTail_childTerm, PacketFormula.atoms]

private theorem packetTail_mem_atoms_log {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) {a : ℝ} (ha : a ∈ terms) :
    PacketAtom.logarithm (C := C) sign j j ∈
      (PacketFormula.transition sign j α terms).atoms := by
  rw [packetTail_transition_eq]
  simp only [PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms, List.nil_append]
  rw [packetTail_atoms_sum]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩)
  simp [packetTail_childTerm, PacketFormula.atoms]

private theorem packetTail_transition_eval {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (sign : Bool) (p : Fin m)
    (α : Space p.val) (terms : List ℝ) (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign p α terms).eval v x =
      v (.raw sign ⟨p.castSucc, α⟩) x -
        (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) * Complex.exp (v (.logarithm sign p p) x)) *
            v (.raw sign (PacketLabel.child p α t)) x).sum := by
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg, PacketFormula.eval,
    packetTail_eval_sum, List.map_map, Function.comp_def]
  ring

private theorem packetTail_listSum_subtype {M : Type} [AddCommMonoid M]
    (s : Finset ℝ) (g : ℝ → M) :
    (s.toList.map g).sum = ∑ a : s, g a.1 := by
  rw [Finset.sum_map_toList, ← Finset.sum_coe_sort]

private def packetTail_transition {C : PacketCore Tag F n b} {hm : 0 < m}
    {R W : PacketRequest m n k b}
    (hW : (tailRequested (⟨0, hm⟩ : Fin m) 0 R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ (tailRequested ⟨0, hm⟩ 0 R).transitions) :
    Hilbert16.OwningSymbols.TailTransitionOn (tailRequested ⟨0, hm⟩ 0 R) C.toPacketAtlas A E
      (fun i => packetTailEval hW (E i)) t B.threshold B.constant :=
  let U := B.transition t (hW.2.2.2.2.2.2.1 t ht)
  have orig (i : ι) := (A.test i).ownerRegion_onTail_subset (packetTailEval hW (E i)).room
  { truncation := U.truncation
    truncation_terms := U.truncation_terms
    remainder := fun i word z => (U.evaluation i).jet word z
    local_remainder := by
      intro i z hz
      let terms := U.truncation.terms
      let formula : PacketFormula C :=
        PacketFormula.transition t.sign t.band t.prefixValues terms.toList
      obtain ⟨W0, v, hW0, hx, hreps, _, hjet⟩ := (U.evaluation i).local_formula z
        ⟨orig i t.sign t.band .fringe hz.1, (sub_le_sub_left hW.2.2.2.2.2.2.2.2.2.2.1 _).trans hz.2.1, hz.2.2⟩
      obtain ⟨parent, hptag, hpdom, hpeq⟩ := hreps _
        (packetTail_mem_atoms_parent t.sign t.band t.prefixValues terms.toList)
      have hptag' := hptag.trans ((E i).raw_lift t.sign t.band t.prefixValues)
      by_cases hterms : terms = ∅
      · have hzdom : z ∈ ((A.test i).geometry.room t.sign t.band).domain :=
          BandRoom.belowSide_subset_domain _
            (BandRoom.fringe_subset_belowSide _ (orig i t.sign t.band .fringe hz.1))
        obtain ⟨_, rate, _, hzU, hrtag, hloc⟩ :=
          ((E i).logarithm t.sign t.band t.band).locally_represented z hzdom
        have hxin : (A.test i).input z ∈
            (C.logarithm t.sign t.band t.band).domain rate :=
          (hloc z ⟨hzU, hzdom⟩).1
        let W := W0 ∩ (C.logarithm t.sign t.band t.band).domain rate
        let childFun : ∀ a : terms,
            (C.toPacketAtlas.raw t.sign
              (PacketLabel.child t.band t.prefixValues a.val)).Representative :=
          fun a => (Finset.notMem_empty a.1 (by simpa [hterms] using a.2)).elim
        let φ : ComplexSpace (n + k) → ℂ := fun x =>
          (C.toPacketAtlas.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value parent x -
            ∑ a : terms,
              Complex.exp (-(a.val : ℂ) *
                Complex.exp ((C.logarithm t.sign t.band t.band).value rate x)) *
                (C.toPacketAtlas.raw t.sign
                  (PacketLabel.child t.band t.prefixValues a.val)).value (childFun a) x
        refine ⟨W, parent, childFun, rate,
          hW0.inter ((C.logarithm t.sign t.band t.band).domain_open rate), ⟨hx, hxin⟩,
          inter_subset_left.trans hpdom, hptag', ?_, inter_subset_right,
          hrtag.trans ((E i).logarithm_lift t.sign t.band t.band), ?_⟩
        · intro a
          have hmem : a.1 ∈ terms := a.2
          rw [hterms] at hmem
          exact (Finset.notMem_empty _ hmem).elim
        · intro word
          rw [hjet word]
          refine packetTail_jet_eqOn (hW0.inter
            ((C.logarithm t.sign t.band t.band).domain_open rate)) ?_ word ⟨hx, hxin⟩
          intro x hxW
          have hformula : formula.eval v x =
              (C.toPacketAtlas.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value parent x - 0 := by
            rw [packetTail_transition_eval, hpeq hxW.1,
              show terms.toList = [] from Finset.toList_eq_nil.mpr hterms,
              List.map_nil, List.sum_nil]
            rfl
          have hzero : (∑ a : terms,
              Complex.exp (-(a.val : ℂ) *
                Complex.exp ((C.logarithm t.sign t.band t.band).value rate x)) *
                (C.toPacketAtlas.raw t.sign
                  (PacketLabel.child t.band t.prefixValues a.val)).value (childFun a) x) = 0 := by
            haveI : IsEmpty (↥terms) := ⟨fun a => (Finset.notMem_empty a.1 (hterms ▸ a.2)).elim⟩
            exact Fintype.sum_empty _
          refine hformula.trans ?_
          refine Eq.trans ?_ rfl
          exact congrArg (fun s =>
            (C.toPacketAtlas.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value parent x - s)
            hzero.symm
      · have hne : terms.Nonempty := Finset.nonempty_iff_ne_empty.mpr hterms
        obtain ⟨a0, ha0⟩ := hne
        obtain ⟨rate, hrtag, hrdom, hreq⟩ := hreps _
          (packetTail_mem_atoms_log t.sign t.band t.prefixValues terms.toList
            (Finset.mem_toList.mpr ha0))
        have hchild_mem (a : terms) :
            PacketAtom.raw t.sign (PacketLabel.child t.band t.prefixValues a.val) ∈
              formula.atoms :=
          packetTail_mem_atoms_child t.sign t.band t.prefixValues terms.toList
            (Finset.mem_toList.mpr a.property)
        choose child hctag hcdom hceq using fun a => hreps _ (hchild_mem a)
        refine ⟨W0, parent, child, rate, hW0, hx, hpdom, hptag', ?_, hrdom,
          hrtag.trans ((E i).logarithm_lift t.sign t.band t.band), ?_⟩
        · intro a
          refine ⟨hcdom a, ?_⟩
          rw [packetTailEval_raw]
          exact hctag a
        · intro word
          rw [hjet word]
          refine packetTail_jet_eqOn hW0 ?_ word hx
          intro x hxW
          rw [packetTail_transition_eval, hpeq hxW]
          have hsum :
              (terms.toList.map fun (a : ℝ) =>
                Complex.exp ((-(a : ℂ)) * Complex.exp (v (.logarithm t.sign t.band t.band) x)) *
                  v (.raw t.sign (PacketLabel.child t.band t.prefixValues a)) x).sum =
              ∑ a : terms,
                Complex.exp (-(a.val : ℂ) *
                  Complex.exp ((C.logarithm t.sign t.band t.band).value rate x)) *
                  (C.toPacketAtlas.raw t.sign
                    (PacketLabel.child t.band t.prefixValues a.val)).value (child a) x := by
            rw [packetTail_listSum_subtype]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hreq hxW, hceq a hxW]
            rfl
          rw [hsum]
          rfl
    estimate := fun i word hw z hz =>
      U.estimate i word (hW.2.2.1 hw) z
        ⟨orig i t.sign t.band .fringe hz.1, (sub_le_sub_left hW.2.2.2.2.2.2.2.2.2.2.1 _).trans hz.2.1, hz.2.2⟩ }

private def packetTailBounds {C : PacketCore Tag F n b} {hm : 0 < m}
    {R W : PacketRequest m n k b}
    (hW : (tailRequested (⟨0, hm⟩ : Fin m) 0 R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E) :
    Hilbert16.OwningSymbols.TailBoundsOn (tailRequested ⟨0, hm⟩ 0 R) C.toPacketAtlas A E B
      (fun i => packetTailEval hW (E i)) :=
  let hlab := hW.1
  let huse := hW.2.2.2.1
  have back : R.backstep ≤ W.backstep := hW.2.2.2.2.2.2.2.2.2.2.1
  let hder := hW.2.2.1
  have orig (i : ι) := (A.test i).ownerRegion_onTail_subset (packetTailEval hW (E i)).room
  { constant := B.constant
    constant_positive := B.constant_positive
    threshold := B.threshold
    threshold_expressions := B.threshold_expressions
    threshold_base := fun _ he => he
    cap_control := by
      intro i j k hij hjk leading free ε hε
      obtain ⟨U, hU⟩ := A.cap_control i j k hij hjk leading free ε hε
      exact ⟨U, fun q u hu hs => hU q u hu ((sub_le_sub_left back _).trans hs)⟩
    coverage := fun i sign α z hw used =>
      (B.coverage i z ⟨(sub_le_sub_left back _).trans hw.1, hw.2⟩).1 sign α
        (tail_demand_inclusion (T := A.test i) hlab huse used)
    growth := fun i sign j α word hw z hz =>
      B.raw_growth i sign j α word (hder hw) z
        ⟨⟨orig i sign j .band hz.1.1, (sub_le_sub_left back _).trans hz.1.2.1, hz.1.2.2⟩,
          tail_demand_inclusion (T := A.test i) hlab huse (PacketTest.mainDemandAt_mono (orig i) hz.2)⟩
    side_growth := fun i sign j α word hw z hz used =>
      B.side_growth i sign j α word (hder hw) z
        ⟨orig i sign j .fringe hz.1, (sub_le_sub_left back _).trans hz.2.1, hz.2.2⟩
        (tail_demand_inclusion (T := A.test i) hlab huse used)
    safe_columns := fun i u col sign j α word hw z hz point =>
      columnPoint_raw col sign j α word (hder hw) (orig i sign j .band hz.1.1)
        ⟨(sub_le_sub_left back _).trans hz.1.2.1, hz.1.2.2⟩
        (tail_demand_inclusion (T := A.test i) hlab huse (PacketTest.mainDemandAt_mono (orig i) hz.2)) point
    sourceCount := B.sourceCount
    sourcePrecision := B.sourcePrecision
    sourcePrecision_positive := B.sourcePrecision_positive
    sources := fun i sign j α hα word hw direction =>
      let atom : PacketAtom C := .raw sign ⟨j.castSucc, α⟩
      let dec := B.sources i sign j atom (Or.inl ⟨α, rfl, tail_requested_inclusion hlab huse hα⟩) word (hder hw) direction
      { count := dec.count
        cutoff := fun _ c => ⟨(E i).cutoffDomain c, (E i).cutoff c⟩
        source := dec.source
        domain := fun _ hz => dec.atom_domain
          ⟨⟨orig i sign j .band hz.1.1, (sub_le_sub_left back _).trans hz.1.2.1, hz.1.2.2⟩,
            tail_demand_inclusion (T := A.test i) hlab huse (PacketTest.mainDemandAt_mono (orig i) hz.2)⟩
        exact_sum := fun z hz => dec.exact_sum z
          ⟨⟨orig i sign j .band hz.1.1, (sub_le_sub_left back _).trans hz.1.2.1, hz.1.2.2⟩,
            tail_demand_inclusion (T := A.test i) hlab huse (PacketTest.mainDemandAt_mono (orig i) hz.2)⟩
        root_count := dec.root_count }
    source_count := fun i sign j α hα word hw direction =>
      B.source_count i sign j (.raw sign ⟨j.castSucc, α⟩)
        (Or.inl ⟨α, rfl, tail_requested_inclusion hlab huse hα⟩) word (hder hw) direction
    source_precision := fun i sign j α hα word hw direction q =>
      B.source_precision i sign j (.raw sign ⟨j.castSucc, α⟩)
        (Or.inl ⟨α, rfl, tail_requested_inclusion hlab huse hα⟩) word (hder hw) direction q
    source_prefactor := fun i sign j α hα word hw direction q =>
      B.source_prefactor i sign j (.raw sign ⟨j.castSucc, α⟩)
        (Or.inl ⟨α, rfl, tail_requested_inclusion hlab huse hα⟩) word (hder hw) direction q
    source_cost := fun i sign j α hα word hw direction q =>
      B.source_cost_lower i sign j (.raw sign ⟨j.castSucc, α⟩)
        (Or.inl ⟨α, rfl, tail_requested_inclusion hlab huse hα⟩) word (hder hw) direction q
    lossFactor := 1
    lossFactor_nonnegative := zero_le_one
    lossOffset := 0
    lossOffset_nonnegative := le_rfl
    losses := fun eta c _ _ i _ _ z U _ hLC _ sign' α hα word hw hzd => by
      have h := hLC.1 sign' α (tail_loss_inclusion (T := A.test i) hlab huse hα) word (hder hw) hzd
      rw [packetTailEval_raw]
      simpa [one_mul, add_zero] using h
    join_losses := fun eta c _ _ i j z hJC sign l α hjl hα word hw hz hzd => by
      have h := hJC.1 sign l α hjl (tail_demand_inclusion (T := A.test i) hlab huse hα) word (hder hw) hz hzd
      rw [packetTailEval_raw]
      simpa [one_mul, add_zero] using h
    transitionThreshold := B.threshold
    transitionThreshold_expressions := B.threshold_expressions
    transitionConstant := B.constant
    transition := fun t ht => packetTail_transition hW A E B t ht }

/-- Forgetting demands of the test does not change the domains of the packet's own tail
evaluation. Source: 04-calculus.tex:93–109,101–127. -/
theorem packetTailEval_weaken {C : PacketCore Tag F n b} {hm : 0 < m}
    {R W W' : PacketRequest m n k b} (hW : (tailRequested (⟨0, hm⟩ : Fin m) 0 R).Refines W)
    (hW' : (tailRequested (⟨0, hm⟩ : Fin m) 0 R).Refines W') (h : W.Refines W')
    {T : PacketTest F n b W'} (E : PacketEvaluation C T) :
    (packetTailEval hW (E.weaken h)).domain = (packetTailEval hW' E).domain := rfl

/- Proof sketch. `atlas := C.toPacketAtlas`, `root_eq := rfl`, `prefix_support` vacuous (no band
before `0`), `formula sign α := ⟨.atom (.raw sign α), …⟩` (the atom itself). `demand R _ :=
tailRequested ⟨0, hm⟩ 0 R` (refines by `tailRequested_refines`/`rfl`; tail, guarded, loose,
raiseSideWeight, growthExtension pass through, as in `backgroundTail_exists`, TailTools.lean).
`evaluate`: domain and raws of `E` (`TailEvalOn` fields from `requested_band` and the request's
domain uses). `growth L K := |K|`, `growthOfBase` from `PacketLabelGrowth` of the demand
(`TailLabelGrowth` has the same shape on the requested labels). `sideNeed := 0`. `bounds`:
`constant`/`threshold`/sources/losses/join losses/safe columns from `B` (the packet's own bounds
on the family request, which refines the demand; `source_base`/`source_join`: the same source
index); transitions from `B.transition t` (`UniformTransition`, PacketBounds.lean:107): same
truncation and `truncation_terms`, `remainder := (evaluation i).jet`, `local_remainder` from
`FormulaEvaluation.local_formula` of `PacketFormula.transition` (each atom's representative
at its own evaluation lift: parent `E.lift sign band` by `raw_lift`, children
`((E i).raw sign child).lift`, rate by `logarithm_lift`), estimate from `B`'s. The helper may add
sub-lemmas in this file. -/
/-- The packet's root-tail evaluation retains the original raw evaluations.
Source: 04-calculus.tex:95–127,356–402. -/
def packetTailEvaluationOfBase {C : PacketCore Tag F n b} {hm : 0 < m}
    {R W : PacketRequest m n k b}
    (hW : (tailRequested (⟨0, hm⟩ : Fin m) 0 R).Refines W)
    {T : PacketTest F n b W} (E : PacketEvaluation C T) :
    TailEvalOn (tailRequested ⟨0, hm⟩ 0 R) C.toPacketAtlas E :=
  packetTailEval hW E

/-- The actual root-tail bounds copy the packet's source decompositions.
Source: 03-separation.tex:174–204; 04-calculus.tex:95–127,356–402. -/
def packetTailBoundsOfBase {C : PacketCore Tag F n b} {hm : 0 < m}
    {R W : PacketRequest m n k b}
    (hW : (tailRequested (⟨0, hm⟩ : Fin m) 0 R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E) :
    Hilbert16.OwningSymbols.TailBoundsOn (tailRequested ⟨0, hm⟩ 0 R) C.toPacketAtlas A E B
      (fun i => packetTailEvaluationOfBase hW (E i)) :=
  packetTailBounds hW A E B

/-- The literal root-tail construction, selected before any family bounds.
Source: 03-separation.tex:91–205; 04-calculus.tex:95–127,356–402. -/
def packetTailCoreOfBase (C : PacketCore Tag F n b) (D : PacketData C) (hm : 0 < m) :
    PacketTailCore C D ⟨0, hm⟩ 0 (fun sign => C.raw sign (rootLabel hm)) :=
  {
    atlas := C.toPacketAtlas
    root_eq := fun _ => rfl
    prefix_support := fun _ _ _ j hj => (Nat.not_lt_zero _ hj).elim
    formula := fun sign α _ => ⟨.atom (.raw sign α), packetRaw_local_formula C sign α⟩
    demand := fun R _ => tailRequested ⟨0, hm⟩ 0 R
    demand_refines := fun R _ => packetTail_refines_self hm R
    demand_guarded := fun _ _ h => h
    demand_loose := fun R _ => packetTail_loose hm R
    demand_raiseSideWeight := fun _ _ _ => rfl
    demand_transitions := fun L R _ _ => TransitionOrigins.identity L.transitions R.transitions
    demand_growthExtension := fun _ _ _ _ h => packetTail_growthExtension (hm := hm) h
    demand_mono := fun _ _ _ _ h => tailRequested_mono ⟨0, hm⟩ 0 h
    demand_itemFits := ⟨ItemDomainLists.empty, fun _ _ _ _ h => tailRequested_itemFits C ⟨0, hm⟩ 0 h⟩
    demand_floor := (tailRequested_open_floor C C.labelDomains_open ⟨0, hm⟩ 0).elim fun Lst h =>
      ⟨Lst, h.1, h.2.1, fun E _ hE => h.2.2 E hE⟩
    evaluate := fun _ _ _ hW _ E => packetTailEval hW E
    evaluate_weaken := fun _ _ _ _ hW hW' h _ _ E => packetTailEval_weaken hW hW' h E
    demand_sameShape := fun _ _ _ _ h => tailRequested_sameShape ⟨0, hm⟩ 0 h
    growth_sameShape := fun _ _ _ _ => rfl
    growth := fun _ K => |K|
    growth_raiseSideWeight := fun _ _ _ => rfl
    growthOfBase := fun _ _ _ hW _ A E L _ K _ hK =>
      packetTail_growthOfBase (L := L) hW A E K hK
    sideNeed := fun _ _ => 0
    sideNeed_raiseSideWeight := fun _ _ _ => rfl
    bounds := fun _ _ _ _ hW _ A E B _ _ _ => ⟨packetTailBounds hW A E B⟩
  }

/-- The packet itself is a tail at its root: its own atlas, demand the requested
part, evaluations those of the packet, growth and bounds those of the family (its
transitions are the packet's uniform transitions, each retained child represented
at its own evaluation lift). Source: 03-separation.tex:91–205; 04-calculus.tex:101–127. -/
theorem packetTail_exists (C : PacketCore Tag F n b) (D : PacketData C) (hm : 0 < m) :
    ∃ T : PacketTailCore C D ⟨0, hm⟩ 0 (fun sign => C.raw sign (rootLabel hm)),
      T.atlas = C.toPacketAtlas := by
  exact ⟨packetTailCoreOfBase C D hm, rfl⟩

end Hilbert16.IndependentDerivatives

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}

theorem packetTailCoreOfBase_readsWords (hm : 0 < m) :
    TailDemandReadsWords (packetTailCoreOfBase C D hm) :=
  fun _ _ sub => sub

end Hilbert16.OwningSymbols
