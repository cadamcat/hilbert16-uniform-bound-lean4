import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.CentralJetIdentity
import Hilbert16.MixedLayers.Weighted.Pending.FinalJetIdentity
import Hilbert16.MixedLayers.Weighted.Pending.PlanChartControlled
import Hilbert16.MixedLayers.Weighted.Pending.PoleRealShift
import Hilbert16.MixedLayers.Weighted.Pending.WeightedJetIdentity
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.InitialUses
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private def columnStartTest {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (strip : ∀ z : ℂ, T.geometry.commonStart < z.re →
      |z.im| < T.ordinary.halfWidth → z ∈ T.ordinary.domain) : PacketTest F n b R :=
  { T with
    ordinary :=
      { T.ordinary with
        start := min T.ordinary.start T.geometry.commonStart
        forward_domain := by
          intro z hz hw
          rcases (min_lt_iff.mp hz) with hs | hs
          · exact T.ordinary.forward_domain z hs hw
          · exact strip z hs hw }
    backstep_room := (min_le_left _ _).trans T.backstep_room }

private def columnStartLiftedEvaluation {Tag : Type} {n : ℕ} {g : LiftedFunction Tag n}
    {D D' : Set ℂ} {input input' : ℂ → ComplexSpace n}
    (hD : D' = D) (hinput : input' = input) (E : LiftedEvaluation g D input) :
    LiftedEvaluation g D' input' :=
  { lift := E.lift
    jet := E.jet
    locally_represented := by
      cases hD
      cases hinput
      exact E.locally_represented }

private def columnStartEvaluation {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (T : PacketTest F n b R)
    (strip : ∀ z : ℂ, T.geometry.commonStart < z.re →
      |z.im| < T.ordinary.halfWidth → z ∈ T.ordinary.domain)
    (E : PacketEvaluation C T) : PacketEvaluation C (columnStartTest T strip) := by
  have hinput : (columnStartTest T strip).input = T.input := rfl
  refine {
    domain := E.domain
    domain_open := E.domain_open
    raw := fun sign α => columnStartLiftedEvaluation rfl hinput (E.raw sign α)
    coverageThreshold := E.coverageThreshold
    coverage_ready := E.coverage_ready
    requested_band := E.requested_band
    lift := E.lift
    root_lifts := E.root_lifts
    raw_lift := E.raw_lift
    background := fun sign j l => columnStartLiftedEvaluation rfl hinput (E.background sign j l)
    logarithm := fun sign j l => columnStartLiftedEvaluation rfl hinput (E.logarithm sign j l)
    background_lift := E.background_lift
    logarithm_lift := E.logarithm_lift
    background_identity := E.background_identity
    logarithm_identity := E.logarithm_identity
    backgroundRawDomain := E.backgroundRawDomain
    backgroundRawDomain_open := E.backgroundRawDomain_open
    backgroundRaw := fun l sign α =>
      columnStartLiftedEvaluation rfl hinput (E.backgroundRaw l sign α)
    backgroundRaw_lift := E.backgroundRaw_lift
    terminalLift := E.terminalLift
    raw_terminal_lift := E.raw_terminal_lift
    backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
    background_zero_prefix := E.background_zero_prefix
    background_zero_value := E.background_zero_value
    requested_domains := E.requested_domains
    cutoffDomain := E.cutoffDomain
    cutoff := fun c => columnStartLiftedEvaluation rfl hinput (E.cutoff c) }

private def columnStartFamily {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) : ControlledPacketTests F b R ι :=
  { T with test := fun i => columnStartTest (T.test i) (fun z hz hw =>
    T.ordinary_forward_strip i z hz (lt_of_eq_of_lt (T.test i).geometry_backstep.symm hz).le hw) }

private theorem columnEventuallyAnd {R : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b R ι} {P Q : ℝ → RateThreshold m → Prop}
    (hP : EventuallyInThreshold T P) (hQ : EventuallyInThreshold T Q) :
    EventuallyInThreshold T (fun K H => P K H ∧ Q K H) := by
  rcases hP with ⟨K₁, H₁, h₁, hp⟩
  rcases hQ with ⟨K₂, H₂, h₂, hq⟩
  refine ⟨max K₁ K₂, ⟨H₁.comparisons ++ H₂.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact h₁ e he
    · exact h₂ e he
  · intro K H hK hH
    have hKeep₁ : ∀ e ∈ H₁.comparisons, e ∈ H.comparisons := fun e he =>
      hH e (List.mem_append_left _ he)
    have hKeep₂ : ∀ e ∈ H₂.comparisons, e ∈ H.comparisons := fun e he =>
      hH e (List.mem_append_right _ he)
    exact ⟨hp K H (le_trans (le_max_left _ _) hK) hKeep₁,
      hq K H (le_trans (le_max_right _ _) hK) hKeep₂⟩

private theorem columnEventuallyForallMem {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) {β : Type} (L : List β)
    (P : ∀ t, t ∈ L → ℝ → RateThreshold m → Prop)
    (h : ∀ t ht, EventuallyInThreshold T (P t ht)) :
    EventuallyInThreshold T (fun K H => ∀ t ht, P t ht K H) := by
  induction L with
  | nil =>
      refine ⟨0, ⟨[]⟩, ?_, ?_⟩
      · intro e he
        simp at he
      · intro K H hK hKeep t ht
        simp at ht
  | cons t L ih =>
      have htail : ∀ t' ht', EventuallyInThreshold T (P t' (List.mem_cons_of_mem t ht')) := by
        intro t' ht'
        exact h t' (List.mem_cons_of_mem t ht')
      have eTail := ih (fun t' ht' => P t' (List.mem_cons_of_mem t ht')) htail
      have eHead := h t List.mem_cons_self
      have eBoth := columnEventuallyAnd eHead eTail
      rcases eBoth with ⟨K₀, H₀, hExpr, hBoth⟩
      refine ⟨K₀, H₀, hExpr, ?_⟩
      intro K H hK hKeep t' ht'
      have hb := hBoth K H hK hKeep
      rcases List.mem_cons.mp ht' with heq | hmem
      · subst t'
        exact hb.1
      · exact hb.2 t' hmem

private theorem columnChartComparison_mem {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) {e : RateExpression m × ℝ}
    (he : ChartComparison e) :
    ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
  rcases he with ⟨j, hj⟩ | ⟨i, j, hij, hj⟩
  · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons j
    exact ⟨t, ht, hj.trans hte.symm⟩
  · obtain ⟨t, ht, hte⟩ := T.gap_comparisons i j hij
    exact ⟨t, ht, hj.trans hte.symm⟩

private theorem columnLabelComponents {m : ℕ} (l : Bool × PacketLabel m)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hband : l.2.1.val < m) (heq : l = (sign, ⟨j.castSucc, α⟩)) :
    sign = l.1 ∧ j = ⟨l.2.1.val, hband⟩ ∧ HEq α l.2.2 := by
  let j₀ : Fin m := ⟨l.2.1.val, hband⟩
  let α₀ : Space j₀.val := l.2.2
  have hlabel : l = (l.1, ⟨j₀.castSucc, α₀⟩) := by
    apply Prod.ext rfl
    apply Sigma.ext
    · exact Fin.ext rfl
    · rfl
  have hpair : (l.1, (⟨j₀.castSucc, α₀⟩ : PacketLabel m)) =
      (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) :=
    hlabel.symm.trans heq
  have hsig : (⟨j₀.castSucc, α₀⟩ : PacketLabel m) = ⟨j.castSucc, α⟩ :=
    congrArg Prod.snd hpair
  have hindex := (Sigma.mk.inj_iff.mp hsig).1
  have hj : j = j₀ := by
    apply Fin.ext
    simpa [j₀] using congrArg Fin.val hindex.symm
  have hα : HEq α l.2.2 := (Sigma.mk.inj_iff.mp hsig).2.symm
  exact ⟨(congrArg Prod.fst hpair).symm, hj, hα⟩

private def ColumnSeparatedLabelProperty {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (X : MixedWeightedChart word A)
    (array : PairedArray m n b)
    (E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (delta : ℝ) (l : Bool × PacketLabel m)
    (_hl : l ∈ requestedMainLabels R) (K₀ : ℝ) (H : RateThreshold m) : Prop :=
  ∀ i sign (j : Fin m) (α : Space j.val), l = (sign, ⟨j.castSucc, α⟩) →
    X.LabelWeighted array sign j α → j ≤ X.binNode →
    ∀ (hν : 0 ≤ X.charge α) (u : ℝ),
      (∀ (q : Fin (X.poleLattices _ hν j.val).count) (zq : ℤ), 2 * delta ≤
        |(X.poleLattices _ hν j.val).multiple q *
            ((X.poleRatio _ hν).value ((X.basePres _ hν).pointAt j.val
              ((T.test i).input (u : ℂ)))).re -
          ((X.poleLattices _ hν j.val).offset q +
            (X.poleLattices _ hν j.val).period q * zq)|) →
      ∀ z, z ∈ ((T.test i).geometry.room sign j).domain →
        z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → z.re = u →
        H.Ready (T.test i).path z.re →
        (X.poleLattices _ hν j.val).Separated
          ((X.poleRatio _ hν).value ((X.basePres _ hν).pointAt j.val
            ((T.test i).input z))) delta

private theorem columnSeparatedLabel_eventually {ι : Type}
    (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b)
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (delta : ℝ) (hδ : 0 < delta) (hδ1 : delta ≤ 1) (l : Bool × PacketLabel m)
    (hl : l ∈ requestedMainLabels (X.plan array R').working) :
    EventuallyInThreshold T (fun K H =>
      ColumnSeparatedLabelProperty T X array E' delta l hl K H) := by
  let T₀ := columnStartFamily T
  have E₀ : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T₀.test i) := by
    intro i
    exact columnStartEvaluation (T.test i)
      (fun z hz hw => T.ordinary_forward_strip i z hz ((T.test i).cut_lt_of_commonStart_lt hz).le hw)
      (E' i)
  obtain ⟨hside, M, pw, εm, hcontrolled⟩ := X.plan_chartControlled array R' T₀ E₀
  have hEmpty : (∀ (i : ι) sign (j : Fin m) (α : Space j.val),
      l = (sign, ⟨j.castSucc, α⟩) → X.LabelWeighted array sign j α → j ≤ X.binNode →
        ∀ hν : 0 ≤ X.charge α, False) →
      EventuallyInThreshold T (fun K H =>
        ColumnSeparatedLabelProperty T X array E' delta l hl K H) := by
    intro hImpossible
    refine ⟨0, ⟨[]⟩, ?_, ?_⟩
    · intro e he
      simp at he
    · intro K H hK hKeep i sign j α heq hp hj hν u hreal z hz admitted hzu hready
      exact False.elim (hImpossible i sign j α heq hp hj hν)
  by_cases hband : l.2.1.val < m
  · let j₀ : Fin m := ⟨l.2.1.val, hband⟩
    let α₀ : Space j₀.val := l.2.2
    have hlabel : l = (l.1, ⟨j₀.castSucc, α₀⟩) := by
      apply Prod.ext rfl
      apply Sigma.ext
      · exact Fin.ext rfl
      · rfl
    by_cases hp₀ : X.LabelWeighted array l.1 j₀ α₀
    · by_cases hj₀ : j₀ ≤ X.binNode
      · by_cases hν₀ : 0 ≤ X.charge α₀
        · have hl₀ : (X.plan array R').working.RequestedMainLabel l.1 ⟨j₀.castSucc, α₀⟩ := by
            have asked := hl
            rw [hlabel] at asked
            exact mem_requestedMainLabels.mp asked
          obtain ⟨H₀, hH₀, hshift⟩ :=
            X.pole_complex_shift (X.charge α₀) hν₀ j₀ hp₀.2.2.1 hj₀
              (X.plan array R').working hside M pw εm delta hδ
          refine ⟨0, H₀, ?_, ?_⟩
          · intro e he
            exact columnChartComparison_mem T (hH₀ e he)
          · intro K H hK hKeep
            intro i sign j α heq hp hj hν u hreal z hz admitted hzu hready
            have hcomponents := columnLabelComponents l hband heq
            rcases hcomponents with ⟨hsign, hj, hα⟩
            subst sign
            subst j
            have hαeq : α = l.2.2 := eq_of_heq hα
            subst α
            have hνeq : hν = hν₀ := Subsingleton.elim _ _
            subst hν
            have hReady₀ : H₀.Ready (T₀.test i).path z.re := fun e he =>
              hready e (hKeep e he)
            have hroomStart : (T.test i).geometry.commonStart < z.re := by
              have hzStart : ((T.test i).geometry.room l.1 j₀).start < z.re := hz.1
              rw [← (T.test i).geometry.common_start l.1 j₀]
              exact hzStart
            have hStart₀ : (T₀.test i).ordinary.start < z.re := by
              change min (T.test i).ordinary.start (T.test i).geometry.commonStart < z.re
              exact lt_of_le_of_lt (min_le_right _ _) hroomStart
            have hWidth₀ : |z.im| < (T₀.test i).ordinary.halfWidth := by
              simpa [T₀, columnStartFamily, columnStartTest] using
                T.ordinary_room_width i l.1 j₀ z hz
            have hJet := X.weighted_jet_eq array (hE i) hl₀ hp₀ admitted
            have hstage : bandStage X.binNode j₀.val = false := by
              simp [bandStage]
              omega
            have hweighted : (T₀.test i).input z ∈ X.weightedDomain _ hν₀ false j₀.val := by
              simpa [T₀, columnStartFamily, columnStartTest, PacketTest.input, hstage] using
                (hJet.1 hν₀).1
            rcases Set.mem_iUnion.mp hweighted with ⟨p, hp⟩
            have hextract :
                (T₀.test i).input z ∈
                  (((X.basePres _ hν₀).withRoomValue (X.room _ hν₀ false p)
                    (X.room_open _ hν₀ false p) (X.value _ hν₀ false p)
                    (X.value_analytic _ hν₀ false p)).restrictBall X.radius X.radius_pos).extractDomain
                    j₀.val := by
              exact hp.1.2
            have hshiftTest := hshift (T₀.test i) (hcontrolled i)
            have hshiftPoint := hshiftTest l.1 z hz hStart₀ hWidth₀ hReady₀ (hrooms i)
            refine PositivePoleLattices.separated_of_real_shift
              (X.poleLattices _ hν₀ j₀.val)
              (((X.poleRatio _ hν₀).value
                ((X.basePres _ hν₀).pointAt j₀.val ((T.test i).input (u : ℂ)))).re)
              delta delta
              ((X.poleRatio _ hν₀).value
                ((X.basePres _ hν₀).pointAt j₀.val ((T.test i).input z))) hδ1 ?_ ?_
            · intro q qz
              simpa only [two_mul] using hreal q qz
            · intro q hsmall
              have hq := hshiftPoint q hsmall
              simpa [T₀, columnStartFamily, columnStartTest, PacketTest.input, hzu] using hq
        · exact hEmpty (by
            intro i sign j α heq hp hj hν
            have hcomponents := columnLabelComponents l hband heq
            rcases hcomponents with ⟨hsign, hj', hα⟩
            subst sign
            subst j
            have hαeq : α = l.2.2 := eq_of_heq hα
            subst α
            exact hν₀ hν)
      · exact hEmpty (by
          intro i sign j α heq hp hj hν
          have hcomponents := columnLabelComponents l hband heq
          rcases hcomponents with ⟨hsign, hj', hα⟩
          subst sign
          subst j
          have hαeq : α = l.2.2 := eq_of_heq hα
          subst α
          exact hj₀ hj)
    · exact hEmpty (by
        intro i sign j α heq hp hj hν
        have hcomponents := columnLabelComponents l hband heq
        rcases hcomponents with ⟨hsign, hj', hα⟩
        subst sign
        subst j
        have hαeq : α = l.2.2 := eq_of_heq hα
        subst α
        exact hp₀ hp)
  · exact hEmpty (by
      intro i sign j α heq hp hj hν
      have hval := congrArg (fun x : Bool × PacketLabel m => x.2.1.val) heq
      exact hband (by rw [hval]; exact j.isLt))

/-- At a column where the real retained ratio is detuned by twice a margin from every pole lattice, the complex
retained ratio is separated by the margin at every evaluated room point of that column, beyond a family threshold.
Source: `08-mixed.tex:129–140,631–634,1510–1528`; `02-flags.tex:858–865`. -/
theorem MixedWeightedChart.weightedColumnSeparated (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type} (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (delta : ℝ) (hδ : 0 < delta) (hδ1 : delta ≤ 1) :
    EventuallyInThreshold T fun _ H => ∀ i sign (j : Fin m) (α : Space j.val),
      (X.plan array R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ → X.LabelWeighted array sign j α →
      j ≤ X.binNode → ∀ (hν : 0 ≤ X.charge α) (u : ℝ),
      (∀ (l : Fin (X.poleLattices _ hν j.val).count) (q : ℤ), 2 * delta ≤
        |(X.poleLattices _ hν j.val).multiple l *
            ((X.poleRatio _ hν).value ((X.basePres _ hν).pointAt j.val ((T.test i).input (u : ℂ)))).re -
          ((X.poleLattices _ hν j.val).offset l + (X.poleLattices _ hν j.val).period l * q)|) →
      ∀ z, z ∈ ((T.test i).geometry.room sign j).domain →
        z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → z.re = u → H.Ready (T.test i).path z.re →
        (X.poleLattices _ hν j.val).Separated
          ((X.poleRatio _ hν).value ((X.basePres _ hν).pointAt j.val ((T.test i).input z))) delta := by
  let W := (X.plan array R').working
  have hLabels : EventuallyInThreshold T (fun K H =>
      ∀ l (hl : l ∈ (requestedMainLabels W).toList),
        ColumnSeparatedLabelProperty T X array E' delta l (Finset.mem_toList.mp hl) K H) := by
    apply columnEventuallyForallMem T (requestedMainLabels W).toList
      (fun l hl K H =>
        ColumnSeparatedLabelProperty T X array E' delta l (Finset.mem_toList.mp hl) K H)
    intro l hl
    exact columnSeparatedLabel_eventually X array R' T seed E' hE hrooms delta hδ hδ1 l
      (Finset.mem_toList.mp hl)
  rcases hLabels with ⟨K₀, H₀, hExpr, hAll⟩
  refine ⟨K₀, H₀, hExpr, ?_⟩
  intro K H hK hKeep
  intro i sign j α hl hp hj hν u hreal z hz admitted hzu hready
  have hlList : (sign, ⟨j.castSucc, α⟩) ∈ (requestedMainLabels W).toList := Finset.mem_toList.mpr (mem_requestedMainLabels.mpr hl)
  exact (hAll K H hK hKeep (sign, ⟨j.castSucc, α⟩) hlList)
    i sign j α rfl hp hj hν u hreal z hz admitted hzu hready

end Hilbert16.MixedLayers
