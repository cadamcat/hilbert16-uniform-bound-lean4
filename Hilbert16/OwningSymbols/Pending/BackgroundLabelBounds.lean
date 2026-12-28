import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.BackgroundAtlas
import Hilbert16.OwningSymbols.BackgroundEval
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.LeafRoom
import Hilbert16.OwningSymbols.Pending.BackgroundDemandMono
import Hilbert16.OwningSymbols.Pending.BackgroundEvaluation
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
/-!
# Label bounds of a background tail

Source: 03-separation.tex:91–205; 04-calculus.tex:101–127,141–158,403–489.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

open Filter
open scoped Topology

/-- Projection onto the ordinary coordinates of an independent chart. -/
private def ordinaryProjectionCLM (n k : ℕ) : ComplexSpace (n + k) →L[ℂ] ComplexSpace n :=
  ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ) (Fin.castAdd k j)

private def ordinaryProjection {n k : ℕ} (x : ComplexSpace (n + k)) : ComplexSpace n :=
  ordinaryProjectionCLM n k x

private theorem ordinaryProjection_apply {n k : ℕ} (x : ComplexSpace (n + k)) (j : Fin n) :
    ordinaryProjection x j = x (Fin.castAdd k j) := rfl

private theorem ordinaryProjection_test_input {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (z : ℂ) :
    ordinaryProjection (T.input z) = T.ordinary.value z := by
  ext j
  simp [ordinaryProjection, ordinaryProjectionCLM, PacketTest.input, Fin.append_left]

/-- The ordinary projection, viewed as a real-linear map. -/
private def ordinaryProjectionRCLM (n k : ℕ) : ComplexSpace (n + k) →L[ℝ] ComplexSpace n :=
  (ordinaryProjectionCLM n k).restrictScalars ℝ

private theorem ordinaryProjectionRCLM_pi_single_castAdd {n k : ℕ} (i : Fin n) (c : ℂ) :
    ordinaryProjectionRCLM n k (Pi.single (Fin.castAdd k i) c : ComplexSpace (n + k)) =
      (Pi.single i c : ComplexSpace n) := by
  ext j
  simp only [ordinaryProjectionRCLM, ordinaryProjectionCLM,
    ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
  by_cases hj : j = i
  · subst hj
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · have hne : Fin.castAdd k j ≠ Fin.castAdd k i := fun h => hj (Fin.castAdd_inj.mp h)
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj]

private theorem ordinaryProjectionRCLM_pi_single_natAdd {n k : ℕ} (i : Fin k) (c : ℂ) :
    ordinaryProjectionRCLM n k (Pi.single (Fin.natAdd n i) c : ComplexSpace (n + k)) = 0 := by
  funext j
  simp only [ordinaryProjectionRCLM, ordinaryProjectionCLM,
    ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Pi.zero_apply]
  have hne : Fin.castAdd k j ≠ Fin.natAdd n i := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  rw [Pi.single_eq_of_ne hne]

private theorem exists_factor_step {n k : ℕ} {U : Set (ComplexSpace n)} (hU : IsOpen U)
    {F : ComplexSpace (n + k) → ℂ} {G : ComplexSpace n → ℂ} (hG : AnalyticOnNhd ℝ G U)
    (hF : ∀ x : ComplexSpace (n + k), ordinaryProjection x ∈ U → F x = G (ordinaryProjection x))
    (j : Fin (n + k)) (im : Bool) :
    ∃ G' : ComplexSpace n → ℂ, AnalyticOnNhd ℝ G' U ∧
      ∀ x : ComplexSpace (n + k), ordinaryProjection x ∈ U →
        fderiv ℝ F x (Pi.single j (if im then Complex.I else 1)) = G' (ordinaryProjection x) := by
  have hP : ∀ y : ComplexSpace (n + k), ordinaryProjectionRCLM n k y = ordinaryProjection y :=
    fun _ => rfl
  refine Fin.addCases (motive := fun j => ∃ G' : ComplexSpace n → ℂ, AnalyticOnNhd ℝ G' U ∧
      ∀ x : ComplexSpace (n + k), ordinaryProjection x ∈ U →
        fderiv ℝ F x (Pi.single j (if im then Complex.I else 1)) = G' (ordinaryProjection x))
    ?_ ?_ j
  · intro i
    refine ⟨fun z => fderiv ℝ G z (Pi.single i (if im then Complex.I else 1)), ?_, ?_⟩
    · have hd : AnalyticOnNhd ℝ (fderiv ℝ G) U := hG.fderiv_of_isOpen hU
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ ℂ
          (Pi.single i (if im then Complex.I else 1))).comp_analyticOnNhd hd
    · intro x hx
      have hxU : ordinaryProjection ⁻¹' U ∈ 𝓝 x :=
        (hU.preimage (ordinaryProjectionCLM n k).continuous).mem_nhds hx
      have heq : F =ᶠ[𝓝 x] fun y => G (ordinaryProjection y) :=
        Filter.eventually_of_mem hxU fun y hy => hF y hy
      have hchain : fderiv ℝ (fun y => G (ordinaryProjection y)) x =
          (fderiv ℝ G (ordinaryProjection x)).comp (ordinaryProjectionRCLM n k) := by
        have hgd : DifferentiableAt ℝ G (ordinaryProjection x) :=
          (hG (ordinaryProjection x) hx).differentiableAt
        have h1 : HasFDerivAt (fun y => G (ordinaryProjectionRCLM n k y))
            ((fderiv ℝ G (ordinaryProjectionRCLM n k x)).comp (ordinaryProjectionRCLM n k)) x :=
          hgd.hasFDerivAt.comp x (ordinaryProjectionRCLM n k).hasFDerivAt
        simpa only [hP] using h1.fderiv
      simp only [heq.fderiv_eq, hchain, ContinuousLinearMap.comp_apply,
        ordinaryProjectionRCLM_pi_single_castAdd]
  · intro i
    refine ⟨0, analyticOnNhd_const, ?_⟩
    intro x hx
    have hxU : ordinaryProjection ⁻¹' U ∈ 𝓝 x :=
      (hU.preimage (ordinaryProjectionCLM n k).continuous).mem_nhds hx
    have heq : F =ᶠ[𝓝 x] fun y => G (ordinaryProjection y) :=
      Filter.eventually_of_mem hxU fun y hy => hF y hy
    have hchain : fderiv ℝ (fun y => G (ordinaryProjection y)) x =
        (fderiv ℝ G (ordinaryProjection x)).comp (ordinaryProjectionRCLM n k) := by
      have hgd : DifferentiableAt ℝ G (ordinaryProjection x) :=
        (hG (ordinaryProjection x) hx).differentiableAt
      have h1 : HasFDerivAt (fun y => G (ordinaryProjectionRCLM n k y))
          ((fderiv ℝ G (ordinaryProjectionRCLM n k x)).comp (ordinaryProjectionRCLM n k)) x :=
        hgd.hasFDerivAt.comp x (ordinaryProjectionRCLM n k).hasFDerivAt
      simpa only [hP] using h1.fderiv
    simp only [heq.fderiv_eq, hchain, ContinuousLinearMap.comp_apply,
      ordinaryProjectionRCLM_pi_single_natAdd, map_zero, Pi.zero_apply]

private theorem ordinaryCoefficient_jet_bounded_local {n k : ℕ} {b : Space n} {c : ComplexOrdinaryGerm b}
    (A : OrdinaryCoefficient n b c) {K : Set (ComplexSpace n)} (hK : IsCompact K)
    (hKA : K ⊆ A.domain) (word : List (ComplexDerivativeSlot (n + k))) :
    ∃ M : ℝ, ∀ x : ComplexSpace (n + k), ordinaryProjection x ∈ K →
      ‖complexIndependentJet word (fun y => A.value (ordinaryProjection y)) x‖ ≤ M := by
  have hmain : ∀ word : List (ComplexDerivativeSlot (n + k)),
      ∃ G : ComplexSpace n → ℂ, AnalyticOnNhd ℝ G A.domain ∧
        ∀ x : ComplexSpace (n + k), ordinaryProjection x ∈ A.domain →
          complexIndependentJet word (fun y => A.value (ordinaryProjection y)) x =
            G (ordinaryProjection x) := by
    intro word
    induction word with
    | nil => exact ⟨A.value, AnalyticOnNhd.restrictScalars (𝕜 := ℝ) A.analytic, fun x _ => rfl⟩
    | cons s rest ih =>
      obtain ⟨j, im⟩ := s
      obtain ⟨G, hG, hGj⟩ := ih
      obtain ⟨G', hG', hG'j⟩ :=
        exists_factor_step (n := n) (k := k) (U := A.domain)
          (F := fun y => complexIndependentJet rest
            (fun z => A.value (ordinaryProjection z)) y) (G := G) A.domain_open hG hGj j im
      exact ⟨G', hG', fun x hx => by
        simpa only [complexIndependentJet] using hG'j x hx⟩
  obtain ⟨G, hG, hGj⟩ := hmain word
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hG.continuousOn.mono hKA)
  exact ⟨M, fun x hx => by rw [hGj x (hKA hx)]; exact hM _ hx⟩

private theorem exceptional_nonnegative_local {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (i : Fin m) : 0 ≤ P.exceptional i := by
  cases h : P.uncappedAnchor i with
  | none => simp only [FreePath.exceptional, h]; norm_num
  | some x =>
    simp only [FreePath.exceptional, h]
    change 0 ≤ Real.log (2 + x)
    apply Real.log_nonneg
    have hx := P.uncapped_positive i x h
    linarith

private theorem enteringExceptional_nonnegative_local {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · exact exceptional_nonnegative_local P _
  · exact le_rfl

private theorem scale_re_positive_local {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j i : Fin m} {z : ℂ}
    (hji : j ≤ i) (hz : z ∈ (G.room sign j).domain) :
    0 < ((G.determination sign j).scale i z).re := by
  have href := G.reference_positive sign j i z.re hz.1
  have hpositive : 0 < P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact hpositive.trans_le (G.retained_buffer sign j i z hji hz)

private theorem logPlusNorm_zero : logPlusNorm 0 = 0 := by
  simp [logPlusNorm]

private theorem logPlusNorm_nonnegative (z : ℂ) : 0 ≤ logPlusNorm z := by
  rw [logPlusNorm]
  exact Real.log_nonneg (le_max_left _ _)

private theorem liftedDefect_congr {g₁ g₂ : LiftedFunction Tag (n + k)} {D₁ D₂ : Set ℂ}
    {input : ℂ → ComplexSpace (n + k)} {L₁ : LiftedEvaluation g₁ D₁ input}
    {L₂ : LiftedEvaluation g₂ D₂ input} (hjet : ∀ w z, L₁.jet w z = L₂.jet w z)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k)) (z : ℂ) :
    liftedDefect L₁ word direction z = liftedDefect L₂ word direction z := by
  have h : L₁.jet = L₂.jet := funext fun w => funext fun z => hjet w z
  cases direction with
  | independent j => simp only [liftedDefect, h]
  | path => simp only [liftedDefect, h]

private theorem liftedDefect_zeroJet {g : LiftedFunction Tag (n + k)} {D : Set ℂ}
    {input : ℂ → ComplexSpace (n + k)} (L : LiftedEvaluation g D input)
    (hjet : L.jet = fun _ _ => 0) (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (z : ℂ) : liftedDefect L word direction z = 0 := by
  have h : L.jet word = fun _ => 0 := by rw [hjet]
  cases direction with
  | independent j => simp only [liftedDefect, hjet]; simp
  | path => simp only [liftedDefect, h]; simp

private lemma requestedBackgroundLabel_of_demand {l p : Fin m} {π : Space p.val}
    {R : PacketRequest m n k b} {W : PacketRequest m n k b}
    (hW : (backgroundDemand l p π R).Refines W)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (ha : (backgroundDemand l p π R).RequestedMainLabel sign ⟨j.castSucc, α⟩) :
    RequestedBackgroundLabel W sign j α l := by
  obtain ⟨u, hu, rest⟩ := backgroundDemand_requested l p π ha
  exact ⟨u, hW.2.2.2.1 u hu, rest⟩

private lemma requestedBackground_use {l p : Fin m} {π : Space p.val}
    {R W : PacketRequest m n k b} {T : PacketTest F n b W}
    (hW : (backgroundDemand l p π R).Refines W)
    {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (ha : T.MainDemandAt (backgroundDemand l p π R) sign α z) :
    T.BackgroundDemandAt W l sign α z := by
  obtain ⟨u, hu, rest⟩ := backgroundDemand_occurrence l p π ha
  exact ⟨u, hW.2.2.2.1 u hu, rest⟩

private def packetSource_weaken {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {H H' : RateThreshold m} (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u)
    (S : PacketSource E sign j H) : PacketSource E sign j H' where
  mechanism := S.mechanism
  value := S.value
  support := S.support
  cost := S.cost
  costLower := S.costLower
  costLower_positive := S.costLower_positive
  cost_comparison := fun z hz hR hne => S.cost_comparison z hz (hready z.re hR) hne
  cost_positive := fun z hz hR hne => S.cost_positive z hz (hready z.re hR) hne
  prefactor := S.prefactor
  prefactor_positive := S.prefactor_positive
  precision := S.precision
  precision_positive := S.precision_positive
  estimate := fun z hz hR => S.estimate z hz (hready z.re hR)

private lemma requestedSourceObject_of_demand (C : PacketCore Tag F n b) {l p : Fin m} {π : Space p.val}
    {R : PacketRequest m n k b} {W : PacketRequest m n k b}
    (hW : (backgroundDemand l p π R).Refines W)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (ha : (backgroundDemand l p π R).RequestedMainLabel sign ⟨j.castSucc, α⟩) :
    RequestedSourceObject (C := C) W sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩) := by
  right; right
  exact ⟨l, α, rfl, requestedBackgroundLabel_of_demand hW ha⟩

private def backgroundSourcesOn {C : PacketCore Tag F n b} {l p : Fin m} {π : Space p.val}
    {R : PacketRequest m n k b} {W : PacketRequest m n k b}
    (hW : (backgroundDemand l p π R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (H : RateThreshold m) (ready : ∀ i u, H.Ready (A.test i).path u → B.threshold.Ready (A.test i).path u)
    (L : ∀ a, TailEvalOn (backgroundDemand l p π R) (restrictedAtlas C l p π) (E a))
    (hL : ∀ a, (∀ sign α, UnderPrefix p π α → (L a).domain sign α = (E a).backgroundRawDomain l sign α ∧
      ∀ word, ((L a).raw sign α).jet word = ((E a).backgroundRaw l sign α).jet word) ∧
      ∀ sign α, ¬ UnderPrefix p π α → ∀ word z, ((L a).raw sign α).jet word z = 0)
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (ha : (backgroundDemand l p π R).RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ (backgroundDemand l p π R).derivatives) (direction : DefectDirection (n + k))
    (hp : UnderPrefix p π ⟨j.castSucc, α⟩) :
    TailSourcesOn (L i) sign j α word direction H where
  count := (B.sources i sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩)
    (requestedSourceObject_of_demand C hW ha) word (hW.2.2.1 hw) direction).count
  cutoff := fun _ c => ⟨(E i).cutoffDomain c, (E i).cutoff c⟩
  source := fun q => packetSource_weaken (ready i)
    ((B.sources i sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩)
      (requestedSourceObject_of_demand C hW ha) word (hW.2.2.1 hw) direction).source q)
  domain := by
    rw [((hL i).1 sign ⟨j.castSucc, α⟩ hp).1]
    intro z hz
    have back : R.backstep ≤ W.backstep := hW.2.2.2.2.2.2.2.2.2.2.1
    have orig := (A.test i).ownerRegion_onTail_subset (L i).room
    exact (B.sources i sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩)
      (requestedSourceObject_of_demand C hW ha) word (hW.2.2.1 hw) direction).atom_domain
        ⟨⟨orig sign j .band hz.1.1, (sub_le_sub_left back _).trans hz.1.2.1, ready i _ hz.1.2.2⟩,
          requestedBackground_use (T := A.test i) hW (PacketTest.mainDemandAt_mono orig hz.2)⟩
  exact_sum := by
    intro z hz
    have back : R.backstep ≤ W.backstep := hW.2.2.2.2.2.2.2.2.2.2.1
    have orig := (A.test i).ownerRegion_onTail_subset (L i).room
    have hcongr := liftedDefect_congr
      (L₁ := (L i).raw sign ⟨j.castSucc, α⟩)
      (L₂ := (E i).backgroundRaw l sign ⟨j.castSucc, α⟩)
      (fun w x => congrFun (((hL i).1 sign ⟨j.castSucc, α⟩ hp).2 w) x)
      word direction z
    rw [hcongr]
    exact (B.sources i sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩)
      (requestedSourceObject_of_demand C hW ha) word (hW.2.2.1 hw) direction).exact_sum z
        ⟨⟨orig sign j .band hz.1.1, (sub_le_sub_left back _).trans hz.1.2.1, ready i _ hz.1.2.2⟩,
          requestedBackground_use (T := A.test i) hW (PacketTest.mainDemandAt_mono orig hz.2)⟩
  root_count := (B.sources i sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩)
    (requestedSourceObject_of_demand C hW ha) word (hW.2.2.1 hw) direction).root_count

private def backgroundSourcesOff {C : PacketCore Tag F n b} {l p : Fin m} {π : Space p.val}
    {R W : PacketRequest m n k b}
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (H : RateThreshold m) (ready : ∀ i u, H.Ready (A.test i).path u → B.threshold.Ready (A.test i).path u)
    (L : ∀ a, TailEvalOn (backgroundDemand l p π R) (restrictedAtlas C l p π) (E a))
    (hL : ∀ a, (∀ sign α, UnderPrefix p π α → (L a).domain sign α = (E a).backgroundRawDomain l sign α ∧
      ∀ word, ((L a).raw sign α).jet word = ((E a).backgroundRaw l sign α).jet word) ∧
      ∀ sign α, ¬ UnderPrefix p π α → ∀ word z, ((L a).raw sign α).jet word z = 0)
    (off : ∀ i sign α, ¬ UnderPrefix p π α → (L i).domain sign α = Set.univ)
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (ha : (backgroundDemand l p π R).RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k))
    (hp : ¬ UnderPrefix p π ⟨j.castSucc, α⟩) :
    TailSourcesOn (L i) sign j α word direction H where
  count := 0
  cutoff := fun q => q.elim0
  source := fun q => q.elim0
  domain := by
    rw [off i sign _ hp]
    exact Set.subset_univ _
  exact_sum := by
    intro z _hz
    have hjet : ((L i).raw sign ⟨j.castSucc, α⟩).jet = fun _ _ => 0 := by
      funext w y
      exact (hL i).2 sign ⟨j.castSucc, α⟩ hp w y
    rw [liftedDefect_zeroJet _ hjet word direction z]
    rw [Finset.univ_eq_empty, Finset.sum_empty]
  root_count := fun _ => rfl

open Classical in
private def backgroundSources {C : PacketCore Tag F n b} {l p : Fin m} {π : Space p.val}
    {R : PacketRequest m n k b} {W : PacketRequest m n k b}
    (hW : (backgroundDemand l p π R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (H : RateThreshold m) (ready : ∀ i u, H.Ready (A.test i).path u → B.threshold.Ready (A.test i).path u)
    (L : ∀ a, TailEvalOn (backgroundDemand l p π R) (restrictedAtlas C l p π) (E a))
    (hL : ∀ a, (∀ sign α, UnderPrefix p π α → (L a).domain sign α = (E a).backgroundRawDomain l sign α ∧
      ∀ word, ((L a).raw sign α).jet word = ((E a).backgroundRaw l sign α).jet word) ∧
      ∀ sign α, ¬ UnderPrefix p π α → ∀ word z, ((L a).raw sign α).jet word z = 0)
    (off : ∀ i sign α, ¬ UnderPrefix p π α → (L i).domain sign α = Set.univ)
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (ha : (backgroundDemand l p π R).RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ (backgroundDemand l p π R).derivatives) (direction : DefectDirection (n + k)) :
    TailSourcesOn (L i) sign j α word direction H :=
  if hp : UnderPrefix p π ⟨j.castSucc, α⟩ then
    backgroundSourcesOn hW A E B H ready L hL i sign j α ha word hw direction hp
  else
    backgroundSourcesOff A E B H ready L hL off i sign j α ha word direction hp

private lemma packetLabel_leaf_eq {α : PacketLabel m} (h : α.1.val = m) :
    ∃ ν : Space m, α = PacketLabel.leaf m ν := by
  rcases α with ⟨⟨v, hv⟩, ν⟩
  dsimp at h
  have : (⟨v, hv⟩ : Fin (m + 1)) = Fin.last m := Fin.ext h
  cases this
  exact ⟨ν, rfl⟩

private lemma packetLabel_band_eq {α : PacketLabel m} (h : α.1.val < m) :
    ∃ (j : Fin m) (β : Space j.val), α = ⟨j.castSucc, β⟩ := by
  rcases α with ⟨⟨v, hv⟩, β⟩
  dsimp at h
  have : (⟨v, hv⟩ : Fin (m + 1)) = (⟨v, h⟩ : Fin m).castSucc := Fin.ext rfl
  cases this
  exact ⟨⟨v, h⟩, β, rfl⟩

private lemma exists_uniform_bound_of_list {α : Type} (l : List α) (P : α → ℝ → Prop)
    (hmono : ∀ a x y, x ≤ y → P a x → P a y)
    (h : ∀ a ∈ l, ∃ M : ℝ, 0 ≤ M ∧ P a M) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ l, P a M := by
  induction l with
  | nil => exact ⟨0, le_rfl, fun a ha => by cases ha⟩
  | cons x l ih =>
    obtain ⟨Mx, hMx0, hMx⟩ := h x (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨Ml, hMl0, hMl⟩ := ih (fun a ha => h a (List.mem_cons.mpr (Or.inr ha)))
    refine ⟨max Mx Ml, le_trans hMx0 (le_max_left _ _), ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hmono a Mx (max Mx Ml) (le_max_left _ _) hMx
    · exact hmono a Ml (max Mx Ml) (le_max_right _ _) (hMl a ha)

private lemma leaf_bound_step {C : PacketCore Tag F n b} {l p : Fin m} {π : Space p.val}
    {R : PacketRequest m n k b} {W : PacketRequest m n k b}
    (hW : (backgroundRoomDemand (C.backgroundAtlas l) l p π R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a))
    (sign : Bool) (ν : Space m)
    (hleaf : (sign, PacketLabel.leaf m ν) ∈ backgroundCutLabels p π R)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (i : ι) (j' : Fin m) (sign' : Bool) (z : ℂ),
        z ∈ ((A.test i).geometry.room sign' j').domain →
        z ∈ (E i).backgroundRawDomain l sign (PacketLabel.leaf m ν) →
        logPlusNorm (((E i).backgroundRaw l sign (PacketLabel.leaf m ν)).jet word z) ≤ M := by
  obtain ⟨ρ, hρ_pos, hball, hclosed⟩ :=
    leafRoomRequestSelected_terminal (Vs := [C.backgroundAtlas l])
      (V := C.backgroundAtlas l) (by simp) (backgroundCutLabels p π R)
      (backgroundDemand l p π R) sign ν hleaf
  let K := Metric.closedBall (germPoint b) (2 * ρ)
  have hK : IsCompact K := isCompact_closedBall (germPoint b) (2 * ρ)
  have hKA : K ⊆ ((C.backgroundAtlas l).coefficient sign ν).domain := by
    intro x hx
    apply hclosed
    rw [Metric.mem_closedBall] at hx ⊢
    linarith
  obtain ⟨M0, hM0⟩ :=
    ordinaryCoefficient_jet_bounded_local ((C.backgroundAtlas l).coefficient sign ν) hK hKA word
  refine ⟨max 0 (Real.log (max 1 M0)), le_max_left 0 _, ?_⟩
  intro i j' sign' z hz_room hz_dom
  obtain ⟨W_nhd, r, hW_open, hz_W, htag, hloc⟩ :=
    ((E i).backgroundRaw l sign (PacketLabel.leaf m ν)).locally_represented z hz_dom
  have hval := (hloc z ⟨hz_W, hz_dom⟩).2 word
  rw [hval]
  have h_ord := ((A.test i).room_ordinary_range hz_room).2
  rcases hW with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hW_larger, _⟩
  have h_ref := hW_larger h_ord
  have h_ball := hball h_ref
  have h_K : (A.test i).ordinary.value z ∈ K := Metric.ball_subset_closedBall h_ball
  have h_proj : ordinaryProjection ((A.test i).input z) = (A.test i).ordinary.value z :=
    ordinaryProjection_test_input (A.test i) z
  have h_proj_K : ordinaryProjection ((A.test i).input z) ∈ K := by
    rw [h_proj]
    exact h_K
  have h_proj_dom : ordinaryProjection ((A.test i).input z) ∈
      ((C.backgroundAtlas l).coefficient sign ν).domain := hKA h_proj_K
  have h_in_r : (A.test i).input z ∈
      ((C.backgroundAtlas l).raw sign (PacketLabel.leaf m ν)).domain r :=
    (hloc z ⟨hz_W, hz_dom⟩).1
  let U := ((C.backgroundAtlas l).raw sign (PacketLabel.leaf m ν)).domain r ∩
    ordinaryProjection ⁻¹' ((C.backgroundAtlas l).coefficient sign ν).domain
  have hU_open : IsOpen U := IsOpen.inter
    (((C.backgroundAtlas l).raw sign (PacketLabel.leaf m ν)).domain_open r)
    (((C.backgroundAtlas l).coefficient sign ν).domain_open.preimage (ordinaryProjectionCLM n k).continuous)
  have hz_U : (A.test i).input z ∈ U := ⟨h_in_r, h_proj_dom⟩
  have heq : ((C.backgroundAtlas l).raw sign (PacketLabel.leaf m ν)).value r =ᶠ[𝓝 ((A.test i).input z)]
      fun y => ((C.backgroundAtlas l).coefficient sign ν).value (ordinaryProjection y) := by
    apply Filter.eventually_of_mem (hU_open.mem_nhds hz_U)
    intro y hy
    exact (C.backgroundAtlas l).terminal_identity sign ν r y hy.1 hy.2
  have hjet_eq := (complexIndependentJet_eventuallyEq heq word).self_of_nhds
  rw [hjet_eq]
  have hnorm := hM0 ((A.test i).input z) h_proj_K
  unfold logPlusNorm
  have h_le : max 1 ‖complexIndependentJet word (fun y => ((C.backgroundAtlas l).coefficient sign ν).value (ordinaryProjection y)) ((A.test i).input z)‖ ≤
      max 1 M0 := max_le_max le_rfl hnorm
  have h1 : 0 < max 1 ‖complexIndependentJet word (fun y => ((C.backgroundAtlas l).coefficient sign ν).value (ordinaryProjection y)) ((A.test i).input z)‖ :=
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have h_mono : Real.log (max 1 ‖complexIndependentJet word (fun y => ((C.backgroundAtlas l).coefficient sign ν).value (ordinaryProjection y)) ((A.test i).input z)‖) ≤
      Real.log (max 1 M0) := Real.log_le_log h1 h_le
  exact le_trans h_mono (le_max_right 0 _)

private lemma leaf_uniform_lossOffset {C : PacketCore Tag F n b} {l p : Fin m} {π : Space p.val}
    {R : PacketRequest m n k b} {W : PacketRequest m n k b}
    (hW : (backgroundRoomDemand (C.backgroundAtlas l) l p π R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) :
    ∃ lossOffset : ℝ, 0 ≤ lossOffset ∧
      ∀ (sign' : Bool) (α : PacketLabel m),
        (sign', α) ∈ backgroundCutLabels p π R →
        α.1.val = m →
        ∀ word ∈ (backgroundDemand l p π R).derivatives,
        ∀ (i : ι) (j : Fin m) (sign : Bool) (z : ℂ),
        z ∈ ((A.test i).geometry.room sign j).domain →
        z ∈ (E i).backgroundRawDomain l sign' α →
        logPlusNorm (((E i).backgroundRaw l sign' α).jet word z) ≤ lossOffset := by
  let P (x : Bool × PacketLabel m) (M : ℝ) : Prop :=
    x.2.1.val = m →
      ∀ word ∈ (backgroundDemand l p π R).derivatives,
      ∀ (i : ι) (j : Fin m) (sign : Bool) (z : ℂ),
      z ∈ ((A.test i).geometry.room sign j).domain →
      z ∈ (E i).backgroundRawDomain l x.1 x.2 →
      logPlusNorm (((E i).backgroundRaw l x.1 x.2).jet word z) ≤ M
  have hmono : ∀ a x y, x ≤ y → P a x → P a y := by
    intro a x y hxy hP hval word hw i j sign z hz hz_dom
    exact le_trans (hP hval word hw i j sign z hz hz_dom) hxy
  have hx_bound : ∀ x ∈ (backgroundCutLabels p π R).toList, ∃ M : ℝ, 0 ≤ M ∧ P x M := by
    intro x hx
    by_cases hval : x.2.1.val = m
    · obtain ⟨ν, hν⟩ := packetLabel_leaf_eq hval
      have hleaf : (x.1, PacketLabel.leaf m ν) ∈ backgroundCutLabels p π R := by
        rw [Finset.mem_toList] at hx
        rw [← hν]
        exact hx
      let Q (w : List (ComplexDerivativeSlot (n + k))) (Mw : ℝ) : Prop :=
        ∀ (i : ι) (j : Fin m) (sign : Bool) (z : ℂ),
        z ∈ ((A.test i).geometry.room sign j).domain →
        z ∈ (E i).backgroundRawDomain l x.1 (PacketLabel.leaf m ν) →
        logPlusNorm (((E i).backgroundRaw l x.1 (PacketLabel.leaf m ν)).jet w z) ≤ Mw
      have hQmono : ∀ a x y, x ≤ y → Q a x → Q a y := by
        intro a x' y' hxy hQ i j sign z hz hz_dom
        exact le_trans (hQ i j sign z hz hz_dom) hxy
      have hQ : ∀ w ∈ (backgroundDemand l p π R).derivatives, ∃ Mw : ℝ, 0 ≤ Mw ∧ Q w Mw := by
        intro w hw
        exact leaf_bound_step hW A E x.1 ν hleaf w
      obtain ⟨M, hM0, hM⟩ := exists_uniform_bound_of_list
        (backgroundDemand l p π R).derivatives.toList Q hQmono
        (fun w hw => hQ w (Finset.mem_toList.mp hw))
      refine ⟨M, hM0, ?_⟩
      intro _ word hw i j sign z hz hz_dom
      rw [hν] at hz_dom ⊢
      exact hM word (Finset.mem_toList.mpr hw) i j sign z hz hz_dom
    · refine ⟨0, le_rfl, fun h => False.elim (hval h)⟩
  obtain ⟨lossOffset, hlossOffset0, h_all⟩ :=
    exists_uniform_bound_of_list (backgroundCutLabels p π R).toList P hmono hx_bound
  refine ⟨lossOffset, hlossOffset0, ?_⟩
  intro sign' α ha hval word hw i j sign z hz hz_dom
  have hmem : (sign', α) ∈ (backgroundCutLabels p π R).toList := Finset.mem_toList.mpr ha
  exact h_all (sign', α) hmem hval word hw i j sign z hz hz_dom

/- Proof sketch. Constant `B.constant`, threshold `B.threshold`. Under the prefix the
jets are those of `(E a).backgroundRaw l sign α` (`backgroundEval_spec`), and every
main occurrence has a matching background occurrence at the same owner.
On the admitted window this gives coverage, growth and side growth. Read
the sources of the same background atom with the same cutoff, costs,
precisions and prefactors, since the defect depends only on the jets.
Losses (`lossFactor 1`): band labels from the numerical background-raw
clause and later-join clause; current scales retain their separate input. Leaf labels are ordinary
coefficients (`terminal_identity`): the tests' ordinary points lie in `W.ordinary.larger`,
inside the cut room at its listed and used terminal indices, hence in
`ball (germPoint b) (2ρ)` whose triple closed ball belongs to the background
coefficient's domain (`leafRoomRequestSelected_terminal`);
the coefficient and its finitely many ordinary jets are bounded on that compact ball
(free-direction jets vanish), giving `lossOffset`. Labels not under the
prefix have zero jets, zero defects (no sources) and zero losses. -/
/-- Label bounds of the background tail along every family with the packet's
differentiated bounds. Source: 03-separation.tex:91–205; 04-calculus.tex:101–158. -/
theorem backgroundLabelBounds (C : PacketCore Tag F n b) (l p : Fin m) (π : Space p.val)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (hG : TailUsesGuarded R)
    (W : PacketRequest m n k b)
    (hW : (backgroundRoomDemand (C.backgroundAtlas l) l p π R).Refines W) (ι : Type)
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E) :
    Nonempty (TailLabelBoundsOn (backgroundDemand l p π R) (restrictedAtlas C l p π) A E B
      (fun a => backgroundEval C l p π R hR W ((backgroundRoomDemand_refines _ _ _ _ _).trans hW)
        (A.test a) (E a))) := by
  have _ := hG
  have hW_bg : (backgroundDemand l p π R).Refines W := (backgroundRoomDemand_refines _ _ _ _ _).trans hW
  let L := fun a => backgroundEval C l p π R hR W hW_bg (A.test a) (E a)
  have orig (i : ι) := (A.test i).ownerRegion_onTail_subset (L i).room
  have hL := fun a => backgroundEval_spec C l p π R hR W hW_bg (A.test a) (E a)
  have off := fun i => backgroundEval_domain_outside C l p π R hR W hW_bg (A.test i) (E i)
  have back : R.backstep ≤ W.backstep := hW_bg.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨lossOffset, hlossOffset0, h_lossOffset⟩ := leaf_uniform_lossOffset hW A E
  refine ⟨{
    constant := B.constant
    constant_positive := B.constant_positive
    threshold := B.threshold
    threshold_expressions := B.threshold_expressions
    threshold_base := fun e he => he
    cap_control := by
      intro i j k hij hjk leading free ε hε
      obtain ⟨U, hU⟩ := A.cap_control i j k hij hjk leading free ε hε
      exact ⟨U, fun q u hu hs => hU q u hu ((sub_le_sub_left back _).trans hs)⟩
    coverage := by
      intro i sign α z hw used
      by_cases hp : UnderPrefix p π α
      · rw [((hL i).1 sign α hp).1]
        obtain ⟨v, hv, rfl, hb, rfl, ho, hz⟩ := requestedBackground_use hW_bg used
        exact (B.coverage i z ⟨(sub_le_sub_left back _).trans hw.1, hw.2⟩).2 v hv l hb ho hz
      · rw [off i sign α hp]
        exact Set.mem_univ _
    growth := by
      intro i sign j α word hw z point
      have hz := orig i sign j .band point.1.1
      have hready : (A.test i).InWindow B.threshold z.re :=
        ⟨(sub_le_sub_left back _).trans point.1.2.1, point.1.2.2⟩
      have ha := PacketTest.mainDemandAt_mono (orig i) point.2
      by_cases hp : UnderPrefix p π ⟨j.castSucc, α⟩
      · rw [((hL i).1 sign ⟨j.castSucc, α⟩ hp).2 word]
        have hreq := requestedBackgroundLabel_of_demand hW_bg ha.requestedMainLabel
        have hhw : word ∈ W.derivatives := hW_bg.2.2.1 hw
        exact B.background_raw_growth i sign j α l hreq word hhw z hz hready
          (requestedBackground_use hW_bg ha)
      · rw [(hL i).2 sign ⟨j.castSucc, α⟩ hp word z]
        rw [logPlusNorm_zero]
        have hscale := scale_re_positive_local (A.test i).geometry le_rfl
          (BandRoom.belowSide_subset_domain _ hz)
        have hexc := enteringExceptional_nonnegative_local (A.test i).path j
        have hC := B.constant_positive
        nlinarith
    side_growth := by
      intro i sign j α word hw z point ha
      have hz := orig i sign j .fringe point.1
      have hready : (A.test i).InWindow B.threshold z.re :=
        ⟨(sub_le_sub_left back _).trans point.2.1, point.2.2⟩
      by_cases hp : UnderPrefix p π ⟨j.castSucc, α⟩
      · rw [((hL i).1 sign ⟨j.castSucc, α⟩ hp).2 word]
        have hreq := requestedBackgroundLabel_of_demand hW_bg ha.requestedMainLabel
        have hhw : word ∈ W.derivatives := hW_bg.2.2.1 hw
        exact B.background_raw_side i sign j α l hreq word hhw z hz hready
          (requestedBackground_use hW_bg ha)
      · rw [(hL i).2 sign ⟨j.castSucc, α⟩ hp word z]
        rw [logPlusNorm_zero]
        have hscale := scale_re_positive_local (A.test i).geometry le_rfl
          (BandRoom.belowSide_subset_domain _ (BandRoom.fringe_subset_belowSide _ hz))
        have hC := B.constant_positive
        nlinarith
    safe_columns := by
      intro i u col sign j α word hw z hz point
      have hband := orig i sign j .band hz.1.1
      have hready : (A.test i).InWindow B.threshold z.re :=
        ⟨(sub_le_sub_left back _).trans hz.1.2.1, hz.1.2.2⟩
      by_cases hp : UnderPrefix p π ⟨j.castSucc, α⟩
      · rw [((hL i).1 sign ⟨j.castSucc, α⟩ hp).2 word]
        exact columnPoint_background col sign j α l
          (requestedBackgroundLabel_of_demand hW_bg hz.2.requestedMainLabel)
          word (hW_bg.2.2.1 hw) hband hready
          (requestedBackground_use hW_bg (PacketTest.mainDemandAt_mono (orig i) hz.2)) point
      · rw [(hL i).2 sign ⟨j.castSucc, α⟩ hp word z, logPlusNorm_zero]
        exact mul_nonneg B.constant_positive.le
          (scale_re_positive_local (A.test i).geometry le_rfl hband.1).le
    sourceCount := B.sourceCount
    sourcePrecision := B.sourcePrecision
    sourcePrecision_positive := B.sourcePrecision_positive
    sources := fun i sign j α ha word hw direction =>
      backgroundSources (C := C) hW_bg A E B B.threshold
        (fun _ _ h => h) L hL off i sign j α ha word hw direction
    source_count := by
      intro i sign j α ha word hw direction
      by_cases hp : UnderPrefix p π ⟨j.castSucc, α⟩
      · unfold backgroundSources
        rw [dif_pos hp]
        exact B.source_count i sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩)
          (requestedSourceObject_of_demand C hW_bg ha) word (hW_bg.2.2.1 hw) direction
      · unfold backgroundSources
        rw [dif_neg hp]
        exact Nat.zero_le _
    source_precision := by
      intro i sign j α ha word hw direction
      by_cases hp : UnderPrefix p π ⟨j.castSucc, α⟩
      · unfold backgroundSources
        rw [dif_pos hp]
        intro q
        exact B.source_precision i sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩)
          (requestedSourceObject_of_demand C hW_bg ha) word (hW_bg.2.2.1 hw) direction q
      · unfold backgroundSources
        rw [dif_neg hp]
        intro q
        exact q.elim0
    source_prefactor := by
      intro i sign j α ha word hw direction
      by_cases hp : UnderPrefix p π ⟨j.castSucc, α⟩
      · unfold backgroundSources
        rw [dif_pos hp]
        intro q
        exact B.source_prefactor i sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩)
          (requestedSourceObject_of_demand C hW_bg ha) word (hW_bg.2.2.1 hw) direction q
      · unfold backgroundSources
        rw [dif_neg hp]
        intro q
        exact q.elim0
    source_cost := by
      intro i sign j α ha word hw direction
      by_cases hp : UnderPrefix p π ⟨j.castSucc, α⟩
      · unfold backgroundSources
        rw [dif_pos hp]
        intro q
        exact B.source_cost_lower i sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩)
          (requestedSourceObject_of_demand C hW_bg ha) word (hW_bg.2.2.1 hw) direction q
      · unfold backgroundSources
        rw [dif_neg hp]
        intro q
        exact q.elim0
    lossFactor := 1
    lossFactor_nonnegative := zero_le_one
    lossOffset := lossOffset
    lossOffset_nonnegative := hlossOffset0
    losses := by
      intro eta c hEta hc i sign j z U hz hLC hsc sign' α ha word hw hz_L
      have hz_L' : z ∈ (L i).domain sign' α := by
        unfold TailEvalOn.lossDomain at hz_L
        split at hz_L
        · exact hz_L.2
        · exact hz_L
      have hLC_nonneg : 0 ≤ eta * U + c := by
        have h := hsc sign j j le_rfl hz
        have h_nonneg : 0 ≤ |(((A.test i).geometry.determination sign j).scale j z).re| +
            logPlusNorm (((A.test i).geometry.determination sign j).scale j z) := by
          have h1 := abs_nonneg (((A.test i).geometry.determination sign j).scale j z).re
          have h2 := logPlusNorm_nonnegative (((A.test i).geometry.determination sign j).scale j z)
          linarith
        exact le_trans h_nonneg h
      by_cases hp : UnderPrefix p π α
      · rw [((hL i).1 sign' α hp).2 word]
        have hz_dom : z ∈ (E i).backgroundRawDomain l sign' α := by
          have hdom_eq := ((hL i).1 sign' α hp).1
          rw [hdom_eq] at hz_L'
          exact hz_L'
        by_cases hband : α.1.val < m
        · obtain ⟨j', β, hβ⟩ := packetLabel_band_eq hband
          subst hβ
          have hreq := requestedBackgroundLabel_of_demand hW_bg ha.requestedMainLabel
          have hhw : word ∈ W.derivatives := hW_bg.2.2.1 hw
          have main := ha.resolve_right (fun h => j'.isLt.ne h.1)
          have hbound := hLC.2.1 sign' j' β l hreq word hhw
            (requestedBackground_use hW_bg main) hz_dom
          linarith
        · have hleaf_val : α.1.val = m := by
            have hle : α.1.val ≤ m := Nat.le_of_lt_succ α.1.isLt
            omega
          have hl := backgroundDemand_terminal_mem ha.requestedMainLabel hleaf_val
          have hbound := h_lossOffset sign' α hl hleaf_val word hw i j sign z hz hz_dom
          linarith
      · rw [(hL i).2 sign' α hp word z]
        rw [logPlusNorm_zero]
        linarith
    join_losses := by
      intro eta c hEta hc i j z hJC sign l' α hjl ha word hw hz_room hz_L
      have hJC_nonneg : 0 ≤ eta * (A.test i).path.joinCost j z.re + c := by
        have h := hJC.2.2.2 sign l' l' hjl le_rfl hz_room
        have h_nonneg : 0 ≤ |(((A.test i).geometry.determination sign l').scale l' z).re| +
            logPlusNorm (((A.test i).geometry.determination sign l').scale l' z) := by
          have h1 := abs_nonneg (((A.test i).geometry.determination sign l').scale l' z).re
          have h2 := logPlusNorm_nonnegative (((A.test i).geometry.determination sign l').scale l' z)
          linarith
        exact le_trans h_nonneg h
      by_cases hp : UnderPrefix p π ⟨l'.castSucc, α⟩
      · rw [((hL i).1 sign ⟨l'.castSucc, α⟩ hp).2 word]
        have hz_dom : z ∈ (E i).backgroundRawDomain l sign ⟨l'.castSucc, α⟩ := by
          have hdom_eq := ((hL i).1 sign ⟨l'.castSucc, α⟩ hp).1
          rw [hdom_eq] at hz_L
          exact hz_L
        have hreq := requestedBackgroundLabel_of_demand hW_bg ha.requestedMainLabel
        have hhw : word ∈ W.derivatives := hW_bg.2.2.1 hw
        have hbound := hJC.2.1 sign l' α l hjl hreq word hhw hz_room
          (requestedBackground_use hW_bg ha) hz_dom
        linarith
      · rw [(hL i).2 sign ⟨l'.castSucc, α⟩ hp word z]
        rw [logPlusNorm_zero]
        linarith
  }⟩

end Hilbert16.OwningSymbols
