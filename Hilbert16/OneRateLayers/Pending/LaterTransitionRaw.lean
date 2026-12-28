import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerLeafBridge
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.LayerTransitionDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.LatePrefixFinite
import Hilbert16.OneRateLayers.Pending.LayerTerminalCoefficient
import Hilbert16.OneRateLayers.Pending.LayerValueWide
import Hilbert16.OneRateLayers.Pending.LeafBridgeAssembly
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Raw functions and degree sums of a layer transition after the leading band

At a present label of a band after the leading node the raw function is the
prefix value of that band; a present non-terminal child carries the prefix value
of the next band, and a present terminal child on the plan room the band-`m`
extraction of its coefficient germ. After the first index of the inverse leading
clock all of them are finite sums over inverse-clock degrees, with one degree
bound for all points of the wide domains; matching multi-indices below the cutoff
are retained terms of the plan.

Source: `07-regular.tex:459–509`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
theorem layerCharge_snoc_of_lead_lt {C : LayerCertificate K S}
    (A : PrimitiveFlagMap (.layer S C) D) {j : ℕ} (α : Space j) (c : ℝ)
    (hj : (layerLeadNode A).val < j) :
    layerCharge A (Fin.snoc α c) = layerCharge A α := by
  unfold layerCharge
  have hj1 : (layerLeadNode A).val < j + 1 := by omega
  rw [dif_pos hj1, dif_pos hj]
  congr 2
  have hcast : (⟨(layerLeadNode A).val, hj1⟩ : Fin (j + 1)) = (⟨(layerLeadNode A).val, hj⟩ : Fin j).castSucc := by
    ext
    rfl
  rw [hcast, Fin.snoc_castSucc]

theorem transitionBudget_le_maxTransitionBudget {m n k : ℕ} {b : Space n}
    (W : PacketRequest m n k b) {t : TransitionRequest m} (ht : t ∈ W.transitions) :
    max 0 t.budget ≤ maxTransitionBudget W := by
  unfold maxTransitionBudget
  generalize W.transitions = l at ht ⊢
  induction l with
  | nil => simp at ht
  | cons u l ih =>
      simp only [List.mem_cons] at ht
      simp only [List.foldr]
      rcases ht with rfl | ht
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih ht)

theorem exists_pow_mul_exp_neg_bound (P : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ P * Real.exp (-(c * x)) ≤ K := by
  classical
  set f : ℝ → ℝ := fun x => (1 + x) ^ P * Real.exp (-(c * x)) with hf
  have hcont : Continuous f := by
    rw [hf]; fun_prop
  have hbase := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (P : ℝ) c hc
  have hupper : Filter.Tendsto
      (fun x : ℝ => (2 : ℝ) ^ P * (x ^ (P : ℝ) * Real.exp (-(c * x))))
      Filter.atTop (nhds 0) := by
    simpa using hbase.const_mul ((2 : ℝ) ^ P)
  have htend : Filter.Tendsto f Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [hf]
      exact mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + x) P) (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : (0 : ℝ) ≤ x := by linarith
      have hle : (1 + x) ^ P ≤ (2 * x) ^ P :=
        pow_le_pow_left₀ (by linarith) (by linarith) P
      calc (1 + x) ^ P * Real.exp (-(c * x)) ≤ (2 * x) ^ P * Real.exp (-(c * x)) := by
            gcongr
        _ = (2 : ℝ) ^ P * (x ^ P * Real.exp (-(c * x))) := by rw [mul_pow]; ring
        _ = (2 : ℝ) ^ P * (x ^ (P : ℝ) * Real.exp (-(c * x))) := by rw [Real.rpow_natCast]
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ x : ℝ, R₀ ≤ x → f x ≤ 1 := by
    have hev : ∀ᶠ x : ℝ in Filter.atTop, f x ∈ Metric.closedBall (0 : ℝ) 1 :=
      htend (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num))
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.1 hev
    refine ⟨R₀, fun x hx => ?_⟩
    have h := hR₀ x hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h
    have := (abs_le.1 h).2
    linarith
  set R := max R₀ 0 with hRdef
  have hRle : ∀ x : ℝ, R ≤ x → f x ≤ 1 := fun x hx => hR₀ x ((le_max_left _ _).trans hx)
  obtain ⟨x₀, -, hx₀max⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0 : ℝ) R).Nonempty from ⟨0, le_refl 0, le_max_right _ _⟩)
    hcont.continuousOn
  refine ⟨max 1 (f x₀), le_trans zero_le_one (le_max_left _ _), fun x hx => ?_⟩
  rcases lt_or_ge x R with h | h
  · exact (hx₀max ⟨hx, le_of_lt h⟩).trans (le_max_right _ _)
  · exact (hRle x h).trans (le_max_left _ _)

theorem exists_poly_exp_absorb (A₁ A₂ : ℝ) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (P Q : ℕ) {d₁ d₂ d₀ : ℝ} (hd₁ : d₀ < d₁) (hd₂ : d₀ < d₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 ≤ r →
      (A₁ * ((1 + r) ^ P * Real.exp (-(d₁ * r))) + A₂ * Real.exp (-(d₂ * r))) *
        (1 + r) ^ Q ≤ K * Real.exp (-(d₀ * r)) := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_pow_mul_exp_neg_bound (P + Q) (sub_pos.mpr hd₁)
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_pow_mul_exp_neg_bound Q (sub_pos.mpr hd₂)
  refine ⟨A₁ * K₁ + A₂ * K₂, add_nonneg (mul_nonneg hA₁ hK₁0) (mul_nonneg hA₂ hK₂0),
    fun r hr => ?_⟩
  have hsplit : Real.exp (-(d₁ * r)) = Real.exp (-((d₁ - d₀) * r)) * Real.exp (-(d₀ * r)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsplit₂ : Real.exp (-(d₂ * r)) = Real.exp (-((d₂ - d₀) * r)) * Real.exp (-(d₀ * r)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : A₁ * ((1 + r) ^ (P + Q) * Real.exp (-((d₁ - d₀) * r))) ≤ A₁ * K₁ :=
    mul_le_mul_of_nonneg_left (hK₁ r hr) hA₁
  have h2 : A₂ * ((1 + r) ^ Q * Real.exp (-((d₂ - d₀) * r))) ≤ A₂ * K₂ :=
    mul_le_mul_of_nonneg_left (hK₂ r hr) hA₂
  calc (A₁ * ((1 + r) ^ P * Real.exp (-(d₁ * r))) + A₂ * Real.exp (-(d₂ * r))) * (1 + r) ^ Q
      = Real.exp (-(d₀ * r)) * (A₁ * ((1 + r) ^ (P + Q) * Real.exp (-((d₁ - d₀) * r))) +
          A₂ * ((1 + r) ^ Q * Real.exp (-((d₂ - d₀) * r)))) := by
        rw [hsplit, hsplit₂, pow_add]; ring
    _ ≤ Real.exp (-(d₀ * r)) * (A₁ * K₁ + A₂ * K₂) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        linarith
    _ = (A₁ * K₁ + A₂ * K₂) * Real.exp (-(d₀ * r)) := by ring

theorem layerRawFun_of_later_parent (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (t : TransitionRequest m)
    (hpres : ¬ labelAbsent (layerTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : layerLeadNode A < t.band) :
    layerRawFun X C A word t.sign ⟨t.band.castSucc, t.prefixValues⟩ =
      layerPrefixValue X C word (layerChartData A) t.band.val (Nat.lt_succ_iff.mp t.band.castSucc.isLt) t.prefixValues := by
  unfold layerRawFun
  have h0 : ¬ (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1 = 0 := by
    intro h
    have hval : t.band.val = 0 := Fin.ext_iff.mp h
    have hlead : (layerLeadNode A).val < t.band.val := hj
    omega
  have hlast : ¬ (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1 = Fin.last m := by
    intro h
    have hval : t.band.castSucc.val = (Fin.last m).val := Fin.ext_iff.mp h
    have hlt : t.band.castSucc.val < m := t.band.isLt
    have heq : (Fin.last m).val = m := rfl
    omega
  have hlead : ¬ (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1.val ≤ (layerLeadNode A).val := by
    intro hle
    have hlt : (layerLeadNode A).val < t.band.val := hj
    have hc : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1.val = t.band.val := rfl
    omega
  rw [if_neg h0]
  rw [if_neg hpres]
  rw [dif_neg hlast]
  rw [if_neg hlead]
  change layerPrefixValue X C word (layerChartData A) t.band.val _ t.prefixValues =
    layerPrefixValue X C word (layerChartData A) t.band.val _ t.prefixValues
  congr 1

/-- A present child of a band after the leading node, below the last band, carries the prefix value of the
next band at the extended prefix. -/
theorem layerRawFun_of_later_child (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (t : TransitionRequest m) (c : ℝ)
    (hc : ¬ labelAbsent (layerTree X C A word) t.sign (PacketLabel.child t.band t.prefixValues c))
    (hj : layerLeadNode A < t.band) (hnt : t.band.val + 1 ≠ m) :
    layerRawFun X C A word t.sign (PacketLabel.child t.band t.prefixValues c) =
      layerPrefixValue X C word (layerChartData A) (t.band.val + 1)
        (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues c) := by
  have hval : (PacketLabel.child t.band t.prefixValues c).1.val = t.band.val + 1 := rfl
  unfold layerRawFun
  have h0 : ¬ (PacketLabel.child t.band t.prefixValues c).1 = 0 := by
    intro h
    have h' := congrArg Fin.val h
    rw [hval] at h'
    simp at h'
  have hlast : ¬ (PacketLabel.child t.band t.prefixValues c).1 = Fin.last m := by
    intro h
    have h' := congrArg Fin.val h
    rw [hval, Fin.val_last] at h'
    exact hnt h'
  have hlead : ¬ (PacketLabel.child t.band t.prefixValues c).1.val ≤ (layerLeadNode A).val := by
    intro hle
    have hlt : (layerLeadNode A).val < t.band.val := hj
    rw [hval] at hle
    omega
  rw [if_neg h0, if_neg hc, dif_neg hlast, if_neg hlead]
  rfl

/-- The first index of a nonzero exponent is below the band count. -/
theorem layer_flagFirstIndex_lt {q : ℕ} {ν : Space q}
    (hpos : 0 < exponentOfCoordinates q ν) : flagFirstIndex ν < q := by
  classical
  have hex : ∃ l : ℕ, ∃ hl : l < q, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra hne
    have hzero : ν = 0 := by
      funext l
      by_contra hl
      exact hne ⟨l.val, l.isLt, hl⟩
    rw [hzero, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  unfold flagFirstIndex
  rw [dif_pos hex]
  obtain ⟨hl, -⟩ := Nat.find_spec hex
  exact hl

/-- At the last band, an extraction depends on the point only through its ordinary part. -/
private theorem layer_extract_last_of_ordinary (E : FlagChartExtension D)
    (P : FlagPresentation E) (hpos : ∀ t, 0 < exponentOfCoordinates m (P.exponent t))
    (α : Space m) (x y : ComplexSpace (n + k)) (hord : complexOrdinaryPart x = complexOrdinaryPart y) :
    P.extract m le_rfl α x = P.extract m le_rfl α y := by
  classical
  have hE : ∀ t, P.Early m t := fun t => layer_flagFirstIndex_lt (hpos t)
  have hpt : ∀ z, P.pointAt m z = (fun _ => (0 : ℂ), complexOrdinaryPart z) := by
    intro z
    unfold FlagPresentation.pointAt
    exact Prod.ext (funext fun t => if_pos (hE t)) rfl
  have hsh : ∀ t, P.shifted m t x = P.shifted m t y := by
    intro t
    have hflag : ∀ z, flagShiftFrom E m (P.exponent t) z = 1 := by
      intro z
      unfold flagShiftFrom
      have hsum : ∑ l : Fin m, (if m ≤ l.val then ((P.exponent t l : ℝ) : ℂ) * flagScales E z l else 0) = 0 :=
        Finset.sum_eq_zero fun l _ => if_neg (not_le.mpr l.isLt)
      rw [hsum, neg_zero, Complex.exp_zero]
    unfold FlagPresentation.shifted
    rw [hflag x, hflag y, one_mul, one_mul, hord]
  unfold FlagPresentation.extract
  refine finsum_congr fun β => ?_
  split_ifs with hM
  · simp only [hpt, hsh, hord]
  · rfl

/-- A present terminal child on the plan room: its raw value is the finite sum over inverse-clock degrees of the
band-`m` extractions of its charge presentation at the point. -/
theorem layerRawFun_of_terminal_child (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (W : PacketRequest m n k b) (t : TransitionRequest m) (c : ℝ)
    (hc : ¬ labelAbsent (layerTree X C A word) t.sign (PacketLabel.child t.band t.prefixValues c))
    (hlast : (PacketLabel.child t.band t.prefixValues c).1 = Fin.last m)
    (hα : W.RequestedMainLabel t.sign (PacketLabel.child t.band t.prefixValues c))
    (x : ComplexSpace (n + k)) (hx : complexOrdinaryPart x ∈ layerPlanRoom X C hC A word W) :
    layerRawFun X C A word t.sign (PacketLabel.child t.band t.prefixValues c) x =
      ∑ᶠ d : ℕ, (layerPresentation X C word (layerChartData A)
          (layerCharge A ((PacketLabel.child t.band t.prefixValues c).terminalExponent hlast)) d).extract m le_rfl
        ((PacketLabel.child t.band t.prefixValues c).terminalExponent hlast) x := by
  set lab := PacketLabel.child t.band t.prefixValues c with hlab
  have hval : lab.1.val = t.band.val + 1 := rfl
  have h0 : ¬ lab.1 = 0 := by
    intro h
    have h' := congrArg Fin.val h
    rw [hval] at h'
    simp at h'
  have hcoef := layerRequestedCoefficient_eq_leafValue X C hC A word W t.sign lab hlast hα hx
  have hraw : layerRawFun X C A word t.sign lab x =
      ((layerJet X C hC A word).coefficient t.sign (lab.terminalExponent hlast)).value
        (complexOrdinaryPart x) := by
    unfold layerRawFun
    rw [if_neg h0, if_neg hc, dif_pos hlast]
    rfl
  rw [hraw, hcoef.2]
  unfold layerLeafValue
  refine finsum_congr fun d => ?_
  have hord : complexOrdinaryPart (Fin.append (complexOrdinaryPart x) (0 : ComplexSpace k)) =
      complexOrdinaryPart x := by
    funext j
    simp [complexOrdinaryPart, Fin.append_left]
  exact layer_extract_last_of_ordinary (layerChartExtension A)
    (layerPresentation X C word (layerChartData A) (layerCharge A (lab.terminalExponent hlast)) d)
    (layerPresentation X C word (layerChartData A) (layerCharge A (lab.terminalExponent hlast)) d).exponent_positive
    (lab.terminalExponent hlast) _ x hord

section LatePointVanishing

open scoped Topology

variable {C : LayerCertificate K S} {E : FlagChartExtension D}

private def t₀ : Fin (m + 3) := ⟨0, by omega⟩
private def t₁ : Fin (m + 3) := ⟨1, by omega⟩
private def t₂ : Fin (m + 3) := ⟨2, by omega⟩

private theorem t₀_zero : (t₀ : Fin (m + 3)) = 0 := by ext; rfl
private theorem t₁_one : (t₁ : Fin (m + 3)) = 1 := by ext; rfl
private theorem t₂_two : (t₂ : Fin (m + 3)) = 2 := by ext; rfl

private theorem layerBandWeight_late (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.layer S C) D) (E : FlagChartExtension D)
    (j κ d : ℕ) (x : ComplexSpace (n + k)) (hσ : layerInverseIndex A < j) :
    layerBandWeight X C word A E j κ d x = 1 := by
  dsimp [layerBandWeight]
  split_ifs with hj
  · exfalso; omega
  · rfl

private theorem layerExponent_two (A : PrimitiveFlagMap (.layer S C) D) :
    layerExponent A t₂ = F.coefficient (layerLeadNode A) := by
  dsimp [layerExponent, t₂]

private theorem layerEarly_two (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (κ d j : ℕ) (hσ : layerInverseIndex A < j) :
    (layerPresentation X C word Y κ d).Early j t₂ := by
  dsimp [FlagPresentation.Early, layerPresentation]
  rw [layerExponent_two]
  exact hσ

private theorem layerPointAt_two (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (κ d j : ℕ) (x : ComplexSpace (n + k)) (hσ : layerInverseIndex A < j) :
    ((layerPresentation X C word Y κ d).pointAt j x).1 t₂ = 0 := by
  dsimp [FlagPresentation.pointAt]
  rw [if_pos (layerEarly_two X C word Y κ d j hσ)]

private def sliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem sliceDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    sliceDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [sliceDirs]

private theorem sliceDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (sliceDirs (n := n) (i :: w)) = sliceDirs w := by
  funext r
  change sliceDirs (n := n) (i :: w) r.succ = sliceDirs (n := n) w r
  simp [sliceDirs]

private theorem profileJet_slice_eq_iterated {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (word : List (Fin p)) {X : ComplexSpace p}
    (hX : (X, c) ∈ room) :
    complexProfileJet word (fun Z => v (Z, c)) X =
      iteratedFDeriv ℂ word.length v (X, c) (sliceDirs word) := by
  induction word generalizing X with
  | nil =>
    simp [complexProfileJet, iteratedFDeriv_zero_apply]
  | cons i rest ih =>
    have hopen : IsOpen {Z : ComplexSpace p | (Z, c) ∈ room} :=
      hroom.preimage (Continuous.prodMk continuous_id continuous_const)
    have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) v (X, c) :=
      (hv (X, c) hX).contDiffAt
    have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length v) (X, c) :=
      hAt.differentiableAt_iteratedFDeriv
        (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
    have hev : complexProfileJet rest (fun Z => v (Z, c)) =ᶠ[𝓝 X]
        fun Z => iteratedFDeriv ℂ rest.length v (Z, c) (sliceDirs rest) := by
      filter_upwards [hopen.mem_nhds hX] with Z hZ
      exact ih hZ
    change fderiv ℂ (complexProfileJet rest (fun Z => v (Z, c))) X (Pi.single i 1) = _
    rw [hev.fderiv_eq]
    let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
      fun y => iteratedFDeriv ℂ rest.length v y (sliceDirs rest)
    have hg : DifferentiableAt ℂ g (X, c) :=
      hdiff.continuousMultilinear_apply_const (sliceDirs rest)
    have hincl : DifferentiableAt ℂ (fun Z : ComplexSpace p => (Z, c)) X := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq]
      exact ((ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).differentiableAt).add
        (differentiableAt_const _)
    have hmap : fderiv ℂ (fun Z : ComplexSpace p => (Z, c)) X =
        ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq, fderiv_add_const]
      exact (ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).hasFDerivAt.fderiv
    have hchain : fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
        fderiv ℂ g (X, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n)) := by
      have hcomp := fderiv_comp (x := X) hg hincl
      rw [show (fun Z => g (Z, c)) = g ∘ fun Z => (Z, c) by rfl, hcomp]
      simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
    have hsucc :=
      hdiff.iteratedFDeriv_succ_apply_left' (m := sliceDirs (n := n) (i :: rest))
    rw [sliceDirs_cons_zero, sliceDirs_cons_tail] at hsucc
    dsimp only [g] at hchain
    rw [hchain]
    exact hsucc.symm

private theorem smallTaylorCoeff_eq_slice_jet {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  rw [smallTaylorCoeff, ← hyeta]
  have h := profileJet_slice_eq_iterated hroom hv y.2 (multiIndexList β) (hyeta.symm ▸ hy)
  unfold sliceDirs at h
  rw [← h]

private theorem layerTheta_sub {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (Y₁ Y₂ : Fin (m + 3) → ℂ) (w : ComplexSpace n) :
    layerTheta Y (Y₁, w) - layerTheta Y (Y₂, w) =
      (∑ l : Fin m, (layerRatioCoeff A l : ℂ) * (Y₁ (layerRatioIndex l) - Y₂ (layerRatioIndex l))) +
        (Y.clock.value w) * (Y₁ 2 - Y₂ 2) := by
  dsimp [layerTheta]
  have h1 : (∑ l : Fin m, (layerRatioCoeff A l : ℂ) * Y₁ (layerRatioIndex l)) -
      (∑ l : Fin m, (layerRatioCoeff A l : ℂ) * Y₂ (layerRatioIndex l)) =
      ∑ l : Fin m, (layerRatioCoeff A l : ℂ) * (Y₁ (layerRatioIndex l) - Y₂ (layerRatioIndex l)) := by
    rw [← Finset.sum_sub_distrib]
    congr 1 with l
    ring
  have h2 : (Y.clock.value w * Y₁ 2) -
      (Y.clock.value w * Y₂ 2) =
      (Y.clock.value w) * (Y₁ 2 - Y₂ 2) := by ring
  linear_combination h1 + h2

private theorem norm_layerTheta_sub_le {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (Y₁ Y₂ : Fin (m + 3) → ℂ) (w : ComplexSpace n) {ρ : ℝ}
    (hdiff : ∀ i, ‖Y₁ i - Y₂ i‖ ≤ ρ) :
    ‖layerTheta Y (Y₁, w) - layerTheta Y (Y₂, w)‖ ≤
      ρ * ((∑ l : Fin m, ‖(layerRatioCoeff A l : ℂ)‖) +
        ‖Y.clock.value w‖) := by
  rw [layerTheta_sub]
  refine (norm_add_le _ _).trans ?_
  have hsum : ‖∑ l : Fin m, (layerRatioCoeff A l : ℂ) * (Y₁ (layerRatioIndex l) - Y₂ (layerRatioIndex l))‖ ≤
      ∑ l : Fin m, ‖(layerRatioCoeff A l : ℂ)‖ * ρ := by
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro l _hl
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hdiff _) (norm_nonneg _)
  have hclock : ‖(Y.clock.value w) * (Y₁ 2 - Y₂ 2)‖ ≤
      ‖Y.clock.value w‖ * ρ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hdiff _) (norm_nonneg _)
  calc ‖∑ l : Fin m, (layerRatioCoeff A l : ℂ) * (Y₁ (layerRatioIndex l) - Y₂ (layerRatioIndex l))‖ +
        ‖(Y.clock.value w) * (Y₁ 2 - Y₂ 2)‖
      ≤ (∑ l : Fin m, ‖(layerRatioCoeff A l : ℂ)‖ * ρ) +
        ‖Y.clock.value w‖ * ρ := add_le_add hsum hclock
    _ = (∑ l : Fin m, ‖(layerRatioCoeff A l : ℂ)‖) * ρ +
        ‖Y.clock.value w‖ * ρ := by rw [Finset.sum_mul]
    _ = ρ * ((∑ l : Fin m, ‖(layerRatioCoeff A l : ℂ)‖) +
        ‖Y.clock.value w‖) := by ring

private theorem radii_prod_eq {p : ℕ} (t₂ : Fin p) {t ρ : ℝ} {β : Fin p → ℕ} {d : ℕ}
    (ht : 0 < t) (hβ : β t₂ < d) :
    (t ^ d) * ∏ i : Fin p, ((if i = t₂ then t else ρ)⁻¹ ^ β i) =
      (∏ i ∈ Finset.univ.erase t₂, ρ⁻¹ ^ β i) * t ^ (d - β t₂) := by
  have hsplit : (∏ i : Fin p, ((if i = t₂ then t else ρ)⁻¹ ^ β i)) =
      (t⁻¹ ^ β t₂) * ∏ i ∈ Finset.univ.erase t₂, ρ⁻¹ ^ β i := by
    have heq := (Finset.mul_prod_erase Finset.univ
      (fun i => (if i = t₂ then t else ρ)⁻¹ ^ β i) (Finset.mem_univ t₂)).symm
    rw [heq, if_pos rfl]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hne : i ≠ t₂ := Finset.ne_of_mem_erase hi
    rw [if_neg hne]
  rw [hsplit]
  have hpowcancel : t ^ d * t⁻¹ ^ β t₂ = t ^ (d - β t₂) := by
    calc
      t ^ d * t⁻¹ ^ β t₂ = t ^ d * (t ^ β t₂)⁻¹ := by rw [← inv_pow]
      _ = t ^ (d - β t₂) := (pow_sub₀ t ht.ne' (Nat.le_of_lt hβ)).symm
  calc t ^ d * ((t⁻¹ ^ β t₂) * ∏ i ∈ Finset.univ.erase t₂, ρ⁻¹ ^ β i)
      = (t ^ d * t⁻¹ ^ β t₂) * ∏ i ∈ Finset.univ.erase t₂, ρ⁻¹ ^ β i := by ring
    _ = t ^ (d - β t₂) * ∏ i ∈ Finset.univ.erase t₂, ρ⁻¹ ^ β i := by rw [hpowcancel]
    _ = (∏ i ∈ Finset.univ.erase t₂, ρ⁻¹ ^ β i) * t ^ (d - β t₂) := by ring

private theorem norm_one_add_theta_bounds {θ : ℂ} (hθ : ‖θ‖ ≤ 1 / 2) :
    ‖(1 : ℂ) + θ‖ ≤ 2 ∧ ‖((1 : ℂ) + θ)⁻¹‖ ≤ 2 := by
  have h1 : ‖(1 : ℂ) + θ‖ ≤ 2 := by
    calc ‖(1 : ℂ) + θ‖ ≤ ‖(1 : ℂ)‖ + ‖θ‖ := norm_add_le _ _
      _ = 1 + ‖θ‖ := by rw [norm_one]
      _ ≤ 1 + 1 / 2 := by linarith
      _ ≤ 2 := by linarith
  have hlow : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + θ‖ := by
    have hsub : 1 - ‖θ‖ ≤ ‖(1 : ℂ) + θ‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-θ)
      rw [norm_neg, sub_neg_eq_add] at this
      rw [norm_one] at this
      exact this
    linarith
  have h2 : ‖((1 : ℂ) + θ)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    have hpos : (0 : ℝ) < 1 / 2 := by norm_num
    have hinv : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    rw [← hinv]
    exact (inv_le_inv₀ (by linarith : 0 < ‖(1 : ℂ) + θ‖) hpos).mpr hlow
  exact ⟨h1, h2⟩

private theorem norm_summand_le (c : ℂ) (y0 : ℂ) (a : ℂ) (y1 : ℂ) (theta : ℂ) (y2 : ℂ)
    (κ ℓ d : ℕ) {R₀ R₁ t : ℝ} (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁) (ht : 0 ≤ t)
    (hy0 : ‖y0‖ ≤ R₀) (hy1 : ‖y1‖ ≤ R₁) (hθ1 : ‖(1 : ℂ) + theta‖ ≤ 2) (hθ2 : ‖((1 : ℂ) + theta)⁻¹‖ ≤ 2)
    (hy2 : ‖y2‖ ≤ t) :
    ‖c * y0 ^ (κ - ℓ) * (a * y1 * (1 + theta)) ^ ℓ * (y2 * (1 + theta)⁻¹) ^ d‖ ≤
      (‖c‖ * R₀ ^ (κ - ℓ) * (‖a‖ * R₁ * 2) ^ ℓ * 2 ^ d) * t ^ d := by
  have heq : ‖c * y0 ^ (κ - ℓ) * (a * y1 * (1 + theta)) ^ ℓ * (y2 * (1 + theta)⁻¹) ^ d‖ =
      ‖c‖ * ‖y0‖ ^ (κ - ℓ) * ‖a * y1 * (1 + theta)‖ ^ ℓ * ‖y2 * (1 + theta)⁻¹‖ ^ d := by
    simp only [norm_mul, norm_pow]
  rw [heq]
  have h0 : ‖y0‖ ^ (κ - ℓ) ≤ R₀ ^ (κ - ℓ) :=
    pow_le_pow_left₀ (norm_nonneg _) hy0 _
  have h1 : ‖a * y1 * (1 + theta)‖ ^ ℓ ≤ (‖a‖ * R₁ * 2) ^ ℓ := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_mul, norm_mul]
    have h1a : ‖y1‖ * ‖1 + theta‖ ≤ R₁ * 2 :=
      mul_le_mul hy1 hθ1 (norm_nonneg ((1 : ℂ) + theta)) hR₁
    calc ‖a‖ * ‖y1‖ * ‖1 + theta‖ = ‖a‖ * (‖y1‖ * ‖1 + theta‖) := by ring
      _ ≤ ‖a‖ * (R₁ * 2) := mul_le_mul_of_nonneg_left h1a (norm_nonneg a)
      _ = ‖a‖ * R₁ * 2 := by ring
  have h2 : ‖y2 * (1 + theta)⁻¹‖ ^ d ≤ (t * 2) ^ d := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_mul]
    exact mul_le_mul hy2 hθ2 (norm_nonneg (((1 : ℂ) + theta)⁻¹)) ht
  have h2' : (t * 2) ^ d = 2 ^ d * t ^ d := by
    rw [mul_pow, mul_comm]
  have hA : ‖c‖ * ‖y0‖ ^ (κ - ℓ) ≤ ‖c‖ * R₀ ^ (κ - ℓ) :=
    mul_le_mul_of_nonneg_left h0 (norm_nonneg c)
  have hpos_AB : 0 ≤ ‖c‖ * R₀ ^ (κ - ℓ) := by positivity
  have hAB : ‖c‖ * ‖y0‖ ^ (κ - ℓ) * ‖a * y1 * (1 + theta)‖ ^ ℓ ≤
      ‖c‖ * R₀ ^ (κ - ℓ) * (‖a‖ * R₁ * 2) ^ ℓ :=
    mul_le_mul hA h1 (by positivity) hpos_AB
  have hpos_ABC : 0 ≤ ‖c‖ * R₀ ^ (κ - ℓ) * (‖a‖ * R₁ * 2) ^ ℓ := by positivity
  have hABC : ‖c‖ * ‖y0‖ ^ (κ - ℓ) * ‖a * y1 * (1 + theta)‖ ^ ℓ * ‖y2 * (1 + theta)⁻¹‖ ^ d ≤
      ‖c‖ * R₀ ^ (κ - ℓ) * (‖a‖ * R₁ * 2) ^ ℓ * (2 ^ d * t ^ d) :=
    mul_le_mul hAB (h2.trans_eq h2') (by positivity) hpos_ABC
  calc ‖c‖ * ‖y0‖ ^ (κ - ℓ) * ‖a * y1 * (1 + theta)‖ ^ ℓ * ‖y2 * (1 + theta)⁻¹‖ ^ d
      ≤ ‖c‖ * R₀ ^ (κ - ℓ) * (‖a‖ * R₁ * 2) ^ ℓ * (2 ^ d * t ^ d) := hABC
    _ = (‖c‖ * R₀ ^ (κ - ℓ) * (‖a‖ * R₁ * 2) ^ ℓ * 2 ^ d) * t ^ d := by ring

private theorem smallTaylorCoeff_eq_slice_jet_at {p n : ℕ}
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ}
    {y : (Fin p → ℂ) × ComplexSpace n} (hv : AnalyticAt ℂ v y) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  obtain ⟨r, hr, han⟩ := Metric.eventually_nhds_iff.mp hv.eventually_analyticAt
  exact smallTaylorCoeff_eq_slice_jet Metric.isOpen_ball han (Metric.mem_ball_self hr) β

private theorem smallTaylorCoeff_norm_le_radii {p n : ℕ}
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ}
    {y0 : (Fin p → ℂ) × ComplexSpace n} (hy0 : AnalyticAt ℂ v y0)
    {r : Fin p → ℝ} (hr : ∀ t, 0 < r t)
    {U : Set (ComplexSpace p)} (hg : AnalyticOnNhd ℂ (fun X => v (X, y0.2)) U)
    {M : ℝ}
    (hUp : ∀ Y : ComplexSpace p, (∀ i, ‖Y i - y0.1 i‖ ≤ r i) → Y ∈ U)
    (hMp : ∀ Y : ComplexSpace p, (∀ i, ‖Y i - y0.1 i‖ ≤ r i) → ‖v (Y, y0.2)‖ ≤ M)
    (β : Fin p → ℕ) :
    ‖smallTaylorCoeff v y0 β‖ ≤ M * ∏ t, (r t)⁻¹ ^ β t := by
  let g : ComplexSpace p → ℂ := fun X => v (X, y0.2)
  have hjet := Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le
    (c := y0.1) (r := r) hg hr hUp hMp β
  rw [smallTaylorCoeff_eq_slice_jet_at hy0 β]
  simpa [g, multiIndexList] using hjet

private theorem real_eq_zero_of_all_small_pow_bounds {a B δ : ℝ} {n : ℕ}
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hδ : 0 < δ) (hn : 0 < n)
    (hbound : ∀ t : ℝ, 0 < t → t < δ → a ≤ B * t ^ n) : a = 0 := by
  by_contra hne
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
  let t := min (min (δ / 2) 1) (a / (2 * (B + 1)))
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have hte : t < δ := by
    have hle : t ≤ δ / 2 :=
      (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have htA : t ≤ a / (2 * (B + 1)) := min_le_right _ _
  have hpow : t ^ n ≤ t := by
    cases n with
    | zero => omega
    | succ m =>
      rw [pow_succ]
      have hm : t ^ m ≤ 1 := by
        calc
          t ^ m ≤ 1 ^ m := pow_le_pow_left₀ ht.le ht1 m
          _ = 1 := one_pow _
      calc
        t ^ m * t ≤ 1 * t := mul_le_mul_of_nonneg_right hm ht.le
        _ = t := by ring
  have hcoeff : B / (2 * (B + 1)) ≤ (1 / 2 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * (B + 1)) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hmul : B * t ≤ a / 2 := by
    calc
      B * t ≤ B * (a / (2 * (B + 1))) := mul_le_mul_of_nonneg_left htA hB
      _ = (B / (2 * (B + 1))) * a := by field_simp
      _ ≤ (1 / 2 : ℝ) * a := mul_le_mul_of_nonneg_right hcoeff ha'.le
      _ = a / 2 := by ring
  have hsmall := hbound t ht hte
  have : a < a := by
    calc
      a ≤ B * t ^ n := hsmall
      _ ≤ B * t := mul_le_mul_of_nonneg_left hpow hB
      _ ≤ a / 2 := hmul
      _ < a := by linarith
  exact (lt_irrefl a) this

private theorem tsum_eq_sum_range {f : ℕ → ℂ} (Dd : ℕ) (hzero : ∀ d > Dd, f d = 0) :
    (∑' d : ℕ, f d) = ∑ d ∈ Finset.range (Dd + 1), f d := by
  apply tsum_eq_sum
  intro d hd
  rw [Finset.mem_range, not_lt] at hd
  apply hzero
  omega

private theorem extract_eq_zero_of_smallTaylorCoeff_zero
    (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hfin : {β | P.Matches j hj α β}.Finite) (x : ComplexSpace (n + k))
    (hzero : ∀ β ∈ hfin.toFinset, smallTaylorCoeff P.value (P.pointAt j x) β = 0) :
    P.extract j hj α x = 0 := by
  rw [P.extract_eq_sum j hj α hfin x]
  apply Finset.sum_eq_zero
  intro β hβ
  rw [hzero β hβ, zero_mul]

private theorem layerValue_smallTaylorCoeff_late_zero
    (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (j : ℕ) (_hj : j ≤ m) (_α : Space j) (hσ : layerInverseIndex A < j)
    (κ d : ℕ) (β : Fin (m + 3) → ℕ) (hβ : β t₂ < d)
    (x : ComplexSpace (n + k)) (hx : x ∈ layerWideDomain X C word Y j) :
    smallTaylorCoeff (layerPresentation X C word Y κ d).value
      ((layerPresentation X C word Y κ d).pointAt j x) β = 0 := by
  set y : (Fin (m + 3) → ℂ) × ComplexSpace n := (layerPresentation X C word Y κ d).pointAt j x
  have hy_room : y ∈ layerWideRoom (B := B) Y := hx.2
  have hy_theta : ‖layerTheta Y y‖ < 1 / 2 := hy_room.2.2
  have han : AnalyticOnNhd ℂ (layerPresentation X C word Y κ d).value (layerWideRoom (B := B) Y) :=
    analyticOnNhd_layerValue_wide X C word Y κ d
  have hy0_an : AnalyticAt ℂ (layerPresentation X C word Y κ d).value y := han y hy_room
  have hyt₂ : y.1 t₂ = 0 := layerPointAt_two X C word Y κ d j x hσ
  set C_θ : ℝ := (∑ l : Fin m, ‖(layerRatioCoeff A l : ℂ)‖) +
    ‖Y.clock.value y.2‖ + 1
  have hC_θ_pos : 0 < C_θ := by positivity
  set margin : ℝ := 1 / 2 - ‖layerTheta Y y‖
  have hmargin_pos : 0 < margin := by
    dsimp [margin]
    linarith [hy_theta]
  set ρ : ℝ := margin / (2 * C_θ)
  have hρ_pos : 0 < ρ := by positivity
  set R₀ := ‖y.1 t₀‖ + ρ
  set R₁ := ‖y.1 t₁‖ + ρ
  have hR₀ : 0 ≤ R₀ := by positivity
  have hR₁ : 0 ≤ R₁ := by positivity
  set termBound := fun ℓ : ℕ =>
    ‖layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y y.2)‖ *
    R₀ ^ (κ - ℓ) * (‖(layerLeadCoeff A : ℂ)‖ * R₁ * 2) ^ ℓ * 2 ^ d
  set M₀ : ℝ := ∑ ℓ ∈ Finset.range (κ + 1), termBound ℓ
  have hM₀ : 0 ≤ M₀ := by positivity
  set B_const : ℝ := M₀ * ∏ i ∈ Finset.univ.erase t₂, ρ⁻¹ ^ β i
  have hB_const : 0 ≤ B_const := by positivity
  have hn : 0 < d - β t₂ := by omega
  set U := {Z : ComplexSpace (m + 3) | (Z, y.2) ∈ layerWideRoom (B := B) Y}
  have hg : AnalyticOnNhd ℂ (fun Z => (layerPresentation X C word Y κ d).value (Z, y.2)) U :=
    fun Z hZ => (han (Z, y.2) hZ).comp₂ analyticAt_id analyticAt_const
  have hbound : ∀ t : ℝ, 0 < t → t < ρ →
      ‖smallTaylorCoeff (layerPresentation X C word Y κ d).value y β‖ ≤ B_const * t ^ (d - β t₂) := by
    intro t ht htr
    have hr : ∀ t_idx : Fin (m + 3), 0 < if t_idx = t₂ then t else ρ := by
      intro t_idx
      split_ifs <;> assumption
    have hpoly : ∀ Y_pt : (Fin (m + 3) → ℂ) × ComplexSpace n, Y_pt.2 = y.2 →
        (∀ t_idx, ‖Y_pt.1 t_idx - y.1 t_idx‖ ≤ if t_idx = t₂ then t else ρ) →
        Y_pt ∈ layerWideRoom (B := B) Y ∧
          ‖(layerPresentation X C word Y κ d).value Y_pt‖ ≤ M₀ * t ^ d := by
      intro Y_pt hY2 hY1
      have hdiff : ∀ i, ‖Y_pt.1 i - y.1 i‖ ≤ ρ := by
        intro i
        have h := hY1 i
        split_ifs at h with hi
        · exact h.trans htr.le
        · exact h
      have htheta_sub := norm_layerTheta_sub_le Y Y_pt.1 y.1 y.2 hdiff
      have heta : (y.1, y.2) = y := Prod.ext rfl rfl
      rw [heta] at htheta_sub
      have htheta_lt : ‖layerTheta Y (Y_pt.1, y.2)‖ < 1 / 2 := by
        have hS : (∑ l : Fin m, ‖(layerRatioCoeff A l : ℂ)‖) +
            ‖Y.clock.value y.2‖ < C_θ := by linarith
        have hmul : ρ * ((∑ l : Fin m, ‖(layerRatioCoeff A l : ℂ)‖) +
            ‖Y.clock.value y.2‖) < margin / 2 := by
          calc ρ * ((∑ l : Fin m, ‖(layerRatioCoeff A l : ℂ)‖) +
              ‖Y.clock.value y.2‖)
            < ρ * C_θ := mul_lt_mul_of_pos_left hS hρ_pos
            _ = margin / 2 := by
              dsimp [ρ]
              field_simp
        have htri : ‖layerTheta Y (Y_pt.1, y.2)‖ ≤
            ‖layerTheta Y y‖ + ‖layerTheta Y (Y_pt.1, y.2) - layerTheta Y y‖ := by
          have := norm_add_le (layerTheta Y y) (layerTheta Y (Y_pt.1, y.2) - layerTheta Y y)
          simpa using this
        calc ‖layerTheta Y (Y_pt.1, y.2)‖
          ≤ ‖layerTheta Y y‖ + ‖layerTheta Y (Y_pt.1, y.2) - layerTheta Y y‖ := htri
          _ ≤ ‖layerTheta Y y‖ + ρ * ((∑ l : Fin m, ‖(layerRatioCoeff A l : ℂ)‖) +
              ‖Y.clock.value y.2‖) := by linarith [htheta_sub]
          _ < ‖layerTheta Y y‖ + margin / 2 := by linarith [hmul]
          _ < ‖layerTheta Y y‖ + margin := by linarith
          _ = 1 / 2 := by dsimp [margin]; ring
      have hY_room : Y_pt ∈ layerWideRoom (B := B) Y :=
        ⟨hY2 ▸ hy_room.1, hY2 ▸ hy_room.2.1,
          by rw [show Y_pt = (Y_pt.1, y.2) from Prod.ext rfl hY2]; exact htheta_lt⟩
      refine ⟨hY_room, ?_⟩
      have htheta_bounds := norm_one_add_theta_bounds htheta_lt.le
      have hy0 : ‖Y_pt.1 0‖ ≤ R₀ := by
        calc ‖Y_pt.1 0‖ = ‖Y_pt.1 t₀‖ := by rw [show (0 : Fin (m + 3)) = t₀ from t₀_zero.symm]
          _ = ‖y.1 t₀ + (Y_pt.1 t₀ - y.1 t₀)‖ := by ring_nf
          _ ≤ ‖y.1 t₀‖ + ‖Y_pt.1 t₀ - y.1 t₀‖ := norm_add_le _ _
          _ ≤ ‖y.1 t₀‖ + ρ := by linarith [hdiff t₀]
      have hy1 : ‖Y_pt.1 1‖ ≤ R₁ := by
        calc ‖Y_pt.1 1‖ = ‖Y_pt.1 t₁‖ := by rw [show (1 : Fin (m + 3)) = t₁ from t₁_one.symm]
          _ = ‖y.1 t₁ + (Y_pt.1 t₁ - y.1 t₁)‖ := by ring_nf
          _ ≤ ‖y.1 t₁‖ + ‖Y_pt.1 t₁ - y.1 t₁‖ := norm_add_le _ _
          _ ≤ ‖y.1 t₁‖ + ρ := by linarith [hdiff t₁]
      have hy2 : ‖Y_pt.1 2‖ ≤ t := by
        have ht₂_diff := hY1 t₂
        rw [if_pos rfl] at ht₂_diff
        calc ‖Y_pt.1 2‖ = ‖Y_pt.1 t₂‖ := by rw [show (2 : Fin (m + 3)) = t₂ from t₂_two.symm]
          _ = ‖Y_pt.1 t₂ - y.1 t₂‖ := by rw [hyt₂, sub_zero]
          _ ≤ t := ht₂_diff
      change ‖layerValue X C word Y κ d Y_pt‖ ≤ M₀ * t ^ d
      rw [show Y_pt = (Y_pt.1, y.2) from Prod.ext rfl hY2]
      dsimp [layerValue]
      refine (norm_sum_le _ _).trans ?_
      have hterms : (∑ ℓ ∈ Finset.range (κ + 1), termBound ℓ * t ^ d) = M₀ * t ^ d := by
        rw [← Finset.sum_mul]
      rw [← hterms]
      apply Finset.sum_le_sum
      intro ℓ hl
      dsimp [termBound]
      apply norm_summand_le
      · exact hR₀
      · exact hR₁
      · exact ht.le
      · exact hy0
      · exact hy1
      · exact htheta_bounds.1
      · exact htheta_bounds.2
      · exact hy2
    have hjet := smallTaylorCoeff_norm_le_radii hy0_an hr hg
      (fun Y_arg hY => (hpoly (Y_arg, y.2) rfl hY).1)
      (fun Y_arg hY => (hpoly (Y_arg, y.2) rfl hY).2) β
    have hprod := radii_prod_eq (ρ := ρ) t₂ ht hβ
    calc ‖smallTaylorCoeff (layerPresentation X C word Y κ d).value y β‖
      ≤ (M₀ * t ^ d) * ∏ t_idx : Fin (m + 3), ((if t_idx = t₂ then t else ρ)⁻¹ ^ β t_idx) := hjet
      _ = M₀ * (t ^ d * ∏ t_idx : Fin (m + 3), ((if t_idx = t₂ then t else ρ)⁻¹ ^ β t_idx)) := by ring
      _ = M₀ * ((∏ i ∈ Finset.univ.erase t₂, ρ⁻¹ ^ β i) * t ^ (d - β t₂)) := by rw [hprod]
      _ = B_const * t ^ (d - β t₂) := by ring
  have hzero := real_eq_zero_of_all_small_pow_bounds
    (norm_nonneg _) hB_const hρ_pos hn hbound
  exact norm_eq_zero.mp hzero


end LatePointVanishing

/-- Beyond a degree bound that depends only on the prefix, the extraction of a late band vanishes on the wide
domain for every charge. -/
theorem layer_extract_late_eq_zero (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} {E : FlagChartExtension D}
    (Y : LayerChartData A E) (j : ℕ) (hj : j ≤ m) (α : Space j) (hσ : layerInverseIndex A < j) (κ : ℕ) :
    ∃ Dd : ℕ, ∀ d : ℕ, Dd < d → ∀ x ∈ layerWideDomain X C word Y j,
      (layerPresentation X C word Y κ d).extract j hj α x = 0 := by
  have hfin : {β | (layerPresentation X C word Y 0 0).Matches j hj α β}.Finite :=
    FlagPresentation.matches_finite _ j hj α
  refine ⟨hfin.toFinset.sup (fun β => β t₂), fun d hd x hx => ?_⟩
  apply extract_eq_zero_of_smallTaylorCoeff_zero (layerPresentation X C word Y κ d) j hj α hfin x
  intro β hβ
  have hβt₂ : β t₂ ≤ hfin.toFinset.sup (fun β => β t₂) := Finset.le_sup (f := fun β => β t₂) hβ
  exact layerValue_smallTaylorCoeff_late_zero X C word Y j hj α hσ κ d β (lt_of_le_of_lt hβt₂ hd) x hx

/-- A late prefix value is, for every degree bound beyond the vanishing bound, the finite sum over degrees of the
extractions on the wide domain. -/
theorem layerPrefixValue_range (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} {E : FlagChartExtension D}
    (Y : LayerChartData A E) (j : ℕ) (hj : j ≤ m) (α : Space j) (hσ : layerInverseIndex A < j) :
    ∃ V : ℕ, ∀ D' : ℕ, V ≤ D' → ∀ x ∈ layerWideDomain X C word Y j,
      layerPrefixValue X C word Y j hj α x =
        ∑ d ∈ Finset.range (D' + 1), (layerPresentation X C word Y (layerCharge A α) d).extract j hj α x := by
  obtain ⟨V, hV⟩ := layer_extract_late_eq_zero X C word Y j hj α hσ (layerCharge A α)
  refine ⟨V, fun D' hD' x hx => ?_⟩
  unfold layerPrefixValue
  have hw : ∀ d : ℕ, layerBandWeight X C word A E j (layerCharge A α) d x = 1 := fun d => by
    unfold layerBandWeight
    rw [if_neg (not_le.mpr hσ)]
  simp only [hw, one_mul]
  apply tsum_eq_sum
  intro d hd
  rw [Finset.mem_range, not_lt] at hd
  exact hV d (by omega) x hx

/-- The charge of the terminal exponent of a child equals the charge of the child's prefix. -/
theorem layerCharge_terminal_snoc {C : LayerCertificate K S}
    {A : PrimitiveFlagMap (.layer S C) D} (t : TransitionRequest m)
    (c : ℝ) (hj : layerLeadNode A < t.band)
    (hlast : (PacketLabel.child t.band t.prefixValues c).1 = Fin.last m) :
    layerCharge A ((PacketLabel.child t.band t.prefixValues c).terminalExponent hlast) =
      layerCharge A t.prefixValues := by
  have hl : (layerLeadNode A).val < t.band.val := hj
  have hl1 : (layerLeadNode A).val < m := lt_trans hl t.band.isLt
  have hl2 : (layerLeadNode A).val < t.band.val + 1 := by omega
  have hν : (PacketLabel.child t.band t.prefixValues c).terminalExponent hlast
      ⟨(layerLeadNode A).val, hl1⟩ = t.prefixValues ⟨(layerLeadNode A).val, hl⟩ := by
    have hcast : (⟨(layerLeadNode A).val, hl2⟩ : Fin (t.band.val + 1)) =
        (⟨(layerLeadNode A).val, hl⟩ : Fin t.band.val).castSucc := Fin.ext rfl
    unfold PacketLabel.terminalExponent PacketLabel.child
    dsimp only
    rw [hcast, Fin.snoc_castSucc]
  unfold layerCharge
  rw [dif_pos hl1, dif_pos hl, hν]

/-- Equal finite sums: an extraction at band `j` and the same extraction written at the index of an equal
prefix agree. -/
theorem layer_extract_cast {E' : FlagChartExtension D} (P : FlagPresentation E') {j j' : ℕ}
    (h : j = j') (hj : j ≤ m) (hj' : j' ≤ m) (α : Space j) (α' : Space j')
    (hα : ∀ i : Fin j, α i = α' (Fin.cast h i)) (x : ComplexSpace (n + k)) :
    P.extract j hj α x = P.extract j' hj' α' x := by
  subst h
  have hαα : α = α' := funext fun i => hα i
  subst hαα
  rfl

/-- The transition of one inverse-clock degree: the degree-`d` extraction of the parent minus the degree-`d`
extractions of the children weighted by their exponentials. -/
noncomputable def layerDegreeTransition (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.layer S C) D) (t : TransitionRequest m) (terms : Finset ℝ)
    (d : ℕ) (x : ComplexSpace (n + k)) : ℂ :=
  (layerPresentation X C word (layerChartData A) (layerCharge A t.prefixValues) d).extract t.band.val
      t.band.isLt.le t.prefixValues x -
    ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (layerChartExtension A) x t.band) *
      (layerPresentation X C word (layerChartData A) (layerCharge A t.prefixValues) d).extract (t.band.val + 1)
        (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues c) x

/-- The transition of a present label after the leading band, as a finite sum over inverse-clock degrees of its
degree transitions, once every child has such a representation, on one set of points with one degree bound. -/
private theorem layer_transition_range_of_children (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (t : TransitionRequest m) (terms : Finset ℝ)
    (hj : layerLeadNode A < t.band) (hσ : layerInverseIndex A < t.band.val)
    (hpres : ¬ labelAbsent (layerTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (Ω : Set (ComplexSpace (n + k)))
    (hΩ : ∀ x ∈ Ω, x ∈ layerWideDomain X C word (layerChartData A) t.band.val)
    (hchild : ∀ c ∈ terms, ∃ V : ℕ, ∀ D' : ℕ, V ≤ D' → ∀ x ∈ Ω,
      layerRawFun X C A word t.sign (PacketLabel.child t.band t.prefixValues c) x =
        ∑ d ∈ Finset.range (D' + 1),
          (layerPresentation X C word (layerChartData A) (layerCharge A t.prefixValues) d).extract (t.band.val + 1)
            (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues c) x) :
    ∃ D : ℕ, ∀ x ∈ Ω, layerTransitionFun X C A word t terms x =
      ∑ d ∈ Finset.range (D + 1), layerDegreeTransition X C word A t terms d x := by
  obtain ⟨Vp, hVp⟩ := layerPrefixValue_range X C word (layerChartData A) t.band.val t.band.isLt.le t.prefixValues hσ
  choose! Vc hVc using hchild
  refine ⟨max Vp (terms.sup Vc), fun x hxΩ => ?_⟩
  have hPar : layerRawFun X C A word t.sign ⟨t.band.castSucc, t.prefixValues⟩ x =
      ∑ d ∈ Finset.range (max Vp (terms.sup Vc) + 1),
        (layerPresentation X C word (layerChartData A) (layerCharge A t.prefixValues) d).extract t.band.val
          t.band.isLt.le t.prefixValues x := by
    rw [layerRawFun_of_later_parent X C A word t hpres hj]
    exact hVp _ (le_max_left _ _) x (hΩ x hxΩ)
  have hCh : ∀ c ∈ terms, layerRawFun X C A word t.sign (PacketLabel.child t.band t.prefixValues c) x =
      ∑ d ∈ Finset.range (max Vp (terms.sup Vc) + 1),
        (layerPresentation X C word (layerChartData A) (layerCharge A t.prefixValues) d).extract (t.band.val + 1)
          (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues c) x := by
    intro c hc
    exact hVc c hc _ ((Finset.le_sup hc).trans (le_max_right _ _)) x hxΩ
  unfold layerTransitionFun layerDegreeTransition
  have hsum' : ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (layerChartExtension A) x t.band) *
      layerRawFun X C A word t.sign (PacketLabel.child t.band t.prefixValues c) x =
      ∑ c ∈ terms, ∑ d ∈ Finset.range (max Vp (terms.sup Vc) + 1),
        Complex.exp (-(c : ℂ) * flagScales (layerChartExtension A) x t.band) *
          (layerPresentation X C word (layerChartData A) (layerCharge A t.prefixValues) d).extract
            (t.band.val + 1) (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues c) x :=
    Finset.sum_congr rfl fun c hc => by rw [hCh c hc, Finset.mul_sum]
  rw [hPar, hsum', Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_comm

/-- A present non-terminal child has a finite degree sum representation on a set of points of its band. -/
theorem layer_child_range_of_ne (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (t : TransitionRequest m) (c : ℝ)
    (hj : layerLeadNode A < t.band) (hσ : layerInverseIndex A < t.band.val + 1)
    (hc : ¬ labelAbsent (layerTree X C A word) t.sign (PacketLabel.child t.band t.prefixValues c))
    (hterm : t.band.val + 1 ≠ m) (Ω : Set (ComplexSpace (n + k)))
    (hΩ : ∀ x ∈ Ω, x ∈ layerWideDomain X C word (layerChartData A) (t.band.val + 1)) :
    ∃ V : ℕ, ∀ D' : ℕ, V ≤ D' → ∀ x ∈ Ω,
      layerRawFun X C A word t.sign (PacketLabel.child t.band t.prefixValues c) x =
        ∑ d ∈ Finset.range (D' + 1),
          (layerPresentation X C word (layerChartData A) (layerCharge A t.prefixValues) d).extract (t.band.val + 1)
            (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues c) x := by
  obtain ⟨V, hV⟩ := layerPrefixValue_range X C word (layerChartData A) (t.band.val + 1)
    (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues c) hσ
  refine ⟨V, fun D' hD' x hx => ?_⟩
  rw [layerRawFun_of_later_child X C A word t c hc hj hterm, hV D' hD' x (hΩ x hx),
    layerCharge_snoc_of_lead_lt A t.prefixValues c hj]

/-- A present terminal child on the plan room has a finite degree sum representation on a set of points of the
wide domain of its band, after the band-`m` extraction is identified with the band-`(j+1)` extraction. -/
theorem layer_child_range_of_eq (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (word : List (Fin a)) (W : PacketRequest m n k b) {A : PrimitiveFlagMap (.layer S C) D}
    (t : TransitionRequest m) (c : ℝ)
    (hj : layerLeadNode A < t.band) (hσ : layerInverseIndex A < t.band.val + 1)
    (hc : ¬ labelAbsent (layerTree X C A word) t.sign (PacketLabel.child t.band t.prefixValues c))
    (hterm : t.band.val + 1 = m) (hα : W.RequestedMainLabel t.sign (PacketLabel.child t.band t.prefixValues c))
    (Ω : Set (ComplexSpace (n + k)))
    (hΩ : ∀ x ∈ Ω, x ∈ layerWideDomain X C word (layerChartData A) (t.band.val + 1))
    (hplan : ∀ x ∈ Ω, complexOrdinaryPart x ∈ layerPlanRoom X C hC A word W) :
    ∃ V : ℕ, ∀ D' : ℕ, V ≤ D' → ∀ x ∈ Ω,
      layerRawFun X C A word t.sign (PacketLabel.child t.band t.prefixValues c) x =
        ∑ d ∈ Finset.range (D' + 1),
          (layerPresentation X C word (layerChartData A) (layerCharge A t.prefixValues) d).extract (t.band.val + 1)
            (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues c) x := by
  have hlast : (PacketLabel.child t.band t.prefixValues c).1 = Fin.last m :=
    Fin.ext (by rw [Fin.val_last]; exact hterm)
  have hle : t.band.val + 1 ≤ m := Nat.succ_le_of_lt t.band.isLt
  obtain ⟨V, hV⟩ := layer_extract_late_eq_zero X C word (layerChartData A) (t.band.val + 1) hle
    (Fin.snoc t.prefixValues c) hσ (layerCharge A t.prefixValues)
  refine ⟨V, fun D' hD' x hx => ?_⟩
  rw [layerRawFun_of_terminal_child X C hC A word W t c hc hlast hα x (hplan x hx)]
  have hconv : ∀ d : ℕ,
      (layerPresentation X C word (layerChartData A)
        (layerCharge A ((PacketLabel.child t.band t.prefixValues c).terminalExponent hlast)) d).extract m le_rfl
        ((PacketLabel.child t.band t.prefixValues c).terminalExponent hlast) x =
      (layerPresentation X C word (layerChartData A) (layerCharge A t.prefixValues) d).extract (t.band.val + 1)
        hle (Fin.snoc t.prefixValues c) x := fun d => by
    rw [layerCharge_terminal_snoc t c hj hlast]
    exact layer_extract_cast _ hterm.symm le_rfl hle _ _ (fun i => rfl) x
  rw [finsum_congr hconv]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (D' + 1)) (fun d hd => ?_)]
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hcon
  rw [not_lt] at hcon
  exact hd (hV d (by omega) x (hΩ x hx))

/-- The transition of a present label after the leading band, as a finite sum over inverse-clock degrees of its
degree transitions on a set of points, with one degree bound for the whole set. -/
theorem layer_transition_range (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D}
    (W : PacketRequest m n k b) (t : TransitionRequest m) (terms : Finset ℝ)
    (hj : layerLeadNode A < t.band) (hσ : layerInverseIndex A < t.band.val)
    (hpres : ¬ labelAbsent (layerTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hchild : ∀ c ∈ terms, ¬ labelAbsent (layerTree X C A word) t.sign (PacketLabel.child t.band t.prefixValues c))
    (hW : ∀ c ∈ terms, W.RequestedMainLabel t.sign (PacketLabel.child t.band t.prefixValues c))
    (Ω : Set (ComplexSpace (n + k)))
    (hΩj : ∀ x ∈ Ω, x ∈ layerWideDomain X C word (layerChartData A) t.band.val)
    (hΩj1 : ∀ x ∈ Ω, x ∈ layerWideDomain X C word (layerChartData A) (t.band.val + 1))
    (hΩplan : t.band.val + 1 = m → ∀ x ∈ Ω, complexOrdinaryPart x ∈ layerPlanRoom X C hC A word W) :
    ∃ D : ℕ, ∀ x ∈ Ω, layerTransitionFun X C A word t terms x =
      ∑ d ∈ Finset.range (D + 1), layerDegreeTransition X C word A t terms d x := by
  have hσ' : layerInverseIndex A < t.band.val + 1 := by omega
  refine layer_transition_range_of_children X C word t terms hj hσ hpres Ω hΩj (fun c hc => ?_)
  by_cases hterm : t.band.val + 1 = m
  · exact layer_child_range_of_eq X C hC word W t c hj hσ' (hchild c hc) hterm (hW c hc) Ω hΩj1
      (hΩplan hterm)
  · exact layer_child_range_of_ne X C word t c hj hσ' (hchild c hc) hterm Ω hΩj1

/-- Near the box room, with the ordinary part held fixed, the layer value is bounded on the polydisc of a fixed radius in
the arguments, and that polydisc lies in the room of the layer presentation. -/

private theorem layer_expOfCoord_add : ∀ (q : ℕ) (x y : Space q),
    exponentOfCoordinates q (x + y) = exponentOfCoordinates q x + exponentOfCoordinates q y
  | 0, _, _ => rfl
  | q + 1, x, y => by
    have ih := layer_expOfCoord_add q (Fin.tail x) (Fin.tail y)
    show toLex ((x + y) 0, exponentOfCoordinates q (Fin.tail (x + y))) =
      toLex (x 0, exponentOfCoordinates q (Fin.tail x)) + toLex (y 0, exponentOfCoordinates q (Fin.tail y))
    rw [show Fin.tail (x + y) = Fin.tail x + Fin.tail y from rfl, ih]
    rfl

/-- A multi-index matching a prefix with a last entry `a` puts `a` among the children of that prefix in the layer
tree. -/
theorem layer_child_of_match (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (sign : Bool) (j : Fin m) (κ d : ℕ)
    (α : Space j.val) (a : ℝ) (β : Fin (m + 3) → ℕ)
    (hβ : (layerPresentation X C word (layerChartData A) κ d).Matches (j.val + 1) j.isLt
      (Fin.snoc α a) β) :
    a ∈ (layerTree X C A word).children sign j α := by
  classical
  set v : Space m := ∑ t : Fin (m + 3), (β t : ℝ) • layerExponent A t with hvdef
  have hnsmul : ∀ (c : ℕ) (x : Space m),
      exponentOfCoordinates m ((c : ℝ) • x) = c • exponentOfCoordinates m x := by
    intro c x
    induction c with
    | zero => simp [exponentOfCoordinates_zero]
    | succ c ihc =>
      rw [Nat.cast_succ, add_smul, one_smul, layer_expOfCoord_add, ihc, succ_nsmul]
  have hsumexp : ∀ s : Finset (Fin (m + 3)),
      exponentOfCoordinates m (∑ t ∈ s, (β t : ℝ) • layerExponent A t) =
        ∑ t ∈ s, (β t) • exponentOfCoordinates m (layerExponent A t) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [exponentOfCoordinates_zero]
    | insert t s hts ih =>
      rw [Finset.sum_insert hts, Finset.sum_insert hts, layer_expOfCoord_add, ih, hnsmul]
  have hmem : exponentOfCoordinates m v ∈ layerExponentMonoid A := by
    rw [hvdef, hsumexp Finset.univ]
    refine AddSubmonoid.sum_mem _ fun t _ => ?_
    have hgen : exponentOfCoordinates m (layerExponent A t) ∈
        AddSubmonoid.closure (Set.range fun t : Fin (m + 3) => exponentOfCoordinates m (layerExponent A t)) :=
      AddSubmonoid.subset_closure ⟨t, rfl⟩
    exact AddSubmonoid.nsmul_mem _ hgen (β t)
  have hvj : v j = a := by
    have h := hβ.2 (Fin.last j.val)
    rw [Fin.snoc_last] at h
    rw [← h, hvdef, Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    rfl
  have hvα : PacketLabel.takePrefix v j = α := by
    funext q
    have h := hβ.2 (Fin.castSucc q)
    rw [Fin.snoc_castSucc] at h
    rw [← h]
    simp only [PacketLabel.takePrefix, hvdef, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  unfold layerTree supportPacketTree
  exact ⟨v, Or.inr hmem, hvα, hvj⟩

/-- A matching child below the cutoff of a transition is one of the retained terms of the plan. -/
theorem layer_term_of_match (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D}
    (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (layerRequestPlan X C hC A word R').working.transitions) (κ d : ℕ) (a : ℝ)
    (ha : a < max 0 t.budget + 1)
    (hβ : ∃ β : Fin (m + 3) → ℕ,
      (layerPresentation X C word (layerChartData A) κ d).Matches (t.band.val + 1) t.band.isLt
        (Fin.snoc t.prefixValues a) β) :
    a ∈ ((layerRequestPlan X C hC A word R').truncation t ht).terms := by
  obtain ⟨β, hβ⟩ := hβ
  have hchild := layer_child_of_match X C word t.sign t.band κ d t.prefixValues a β hβ
  have hcut : ((layerRequestPlan X C hC A word R').truncation t ht).cutoff = max 0 t.budget + 1 := rfl
  rw [((layerRequestPlan X C hC A word R').truncation t ht).exact_terms a]
  exact ⟨hchild, by rw [hcut]; exact ha⟩

end Hilbert16.OneRateLayers
