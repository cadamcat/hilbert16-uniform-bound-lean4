import Hilbert16.Blueprint.CoupledPackets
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
import Hilbert16.ChildIsolation.FiniteBudget
import Hilbert16.ChildIsolation.IsolationFormula
import Hilbert16.ChildIsolation.LaterScale
import Hilbert16.ChildIsolation.Pending.LiftedEmptyJet
import Hilbert16.Separation.BandComparisons
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.DefectPropagation
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.SecondaryCosine
/-
Finite child isolation: a dependent next band on the parent collar.

A background gap between the parent determination and the next determination
spreads through the triangular logarithms by a fixed polynomial. The resulting
logarithm gap perturbs the contour hierarchy by twice that gap times the
path scale. A requested raw jet of that next band, read on the parent collar,
then has logarithmic norm at most an arbitrary multiple of the parent join
cost plus the fixed entering constant. On a thin collar a nonpositive parent
gap multiplies that jet by a decaying factor and keeps the same constant.
One later term of the selected transition has that decay, and a finite sum
of those later terms keeps one precision and one far threshold.
A transition tail of budget above the selected exponent joins that sum.
On the parent collar the empty isolation jet is that decay plus the
earlier children. An earlier upgrade on that collar absorbs the positive
gap by one quarter of its precision. The upgrade and the current
evaluation have one empty jet wherever both domains contain the point.
A level-p uniform transition supplies that isolation tail once its
readiness follows from the coupled control. A requested child label
supplies the isolation-formula evaluation on the parent collar.
Source: 03-separation.tex:132–147,149–154,1080–1104.
-/
noncomputable section

namespace Hilbert16.ChildIsolation

open Hilbert16.Blueprint
open Hilbert16.Separation
open scoped BigOperators

/-- Reference logarithms on a collar, shifted by the vanishing error, are a
uniform upper bound for every later real part. -/
theorem collar_reference_log_bound {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m)
    (z : ℂ) (hz : z ∈ (G.room sign j).domain) (l : Fin m) (hl : j ≤ l) :
    ((G.determination sign j).logarithm l z).re ≤
      (∑ t : Fin m, P.referenceLog t z.re) + G.error.value z.re := by
  have hstart : (G.room sign j).start < z.re := hz.1
  have href : ∀ t : Fin m, 0 ≤ P.referenceLog t z.re := fun t => by
    linarith [G.reference_positive sign j t z.re hstart]
  have hreal := G.angular_real sign j l z hl hz
  have hupper : ((G.determination sign j).logarithm l z).re ≤
      P.referenceLog l z.re + G.error.value z.re := by
    linarith [(abs_le.mp hreal).2]
  have hterm : P.referenceLog l z.re ≤ ∑ t : Fin m, P.referenceLog t z.re :=
    Finset.single_le_sum (fun t _ => href t) (Finset.mem_univ l)
  calc ((G.determination sign j).logarithm l z).re
      ≤ P.referenceLog l z.re + G.error.value z.re := hupper
    _ ≤ (∑ t : Fin m, P.referenceLog t z.re) + G.error.value z.re :=
        add_le_add hterm le_rfl
    _ = (∑ t : Fin m, P.referenceLog t z.re) + G.error.value z.re := rfl

/-- On the parent collar, a background gap bounds the next band's logarithm
difference by a fixed polynomial in that gap. -/
theorem next_log_gap_of_background {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m)
    (h : j.val + 1 < m) (z : ℂ) (hz : z ∈ (G.room sign j).collar)
    {B : ℝ} (hB : 0 ≤ B)
    (hback : ∀ l : Fin m, ⟨j.val + 1, h⟩ ≤ l →
      ‖(G.determination sign j).background z l -
        (G.determination sign ⟨j.val + 1, h⟩).background z l‖ ≤ B) :
    ‖(G.determination sign ⟨j.val + 1, h⟩).logarithm ⟨j.val + 1, h⟩ z -
        (G.determination sign j).logarithm ⟨j.val + 1, h⟩ z‖ ≤
      B * (1 + flagCoefficientNormSum F * Real.exp
        ((∑ t ∈ Finset.univ.filter (fun t : Fin m => ⟨j.val + 1, h⟩ < t),
            P.referenceLog t z.re) + G.error.value z.re)) ^
          (m - (⟨j.val + 1, h⟩ : Fin m).val) := by
  let i : Fin m := ⟨j.val + 1, h⟩
  let later := Finset.univ.filter (fun t : Fin m => i < t)
  let L := (∑ t ∈ later, P.referenceLog t z.re) + G.error.value z.re
  have hji : j < i := by
    rw [Fin.lt_def]
    exact Nat.lt_succ_self j.val
  have hdom : z ∈ (G.room sign j).domain := hz.1
  have hnext : z ∈ (G.room sign i).domain :=
    G.fringe_overlap sign j h (BandRoom.collar_subset_fringe _ hz)
  have hstart : (G.room sign j).start < z.re := hdom.1
  have href : ∀ t : Fin m, 0 ≤ P.referenceLog t z.re := fun t => by
    linarith [G.reference_positive sign j t z.re hstart]
  have hlater (roomIndex : Fin m) (hroom : z ∈ (G.room sign roomIndex).domain)
      (l : Fin m) (hl : i < l) (hindex : roomIndex ≤ l) :
      ((G.determination sign roomIndex).logarithm l z).re ≤ L := by
    have hreal := G.angular_real sign roomIndex l z hindex hroom
    have hupper : ((G.determination sign roomIndex).logarithm l z).re ≤
        P.referenceLog l z.re + G.error.value z.re := by
      linarith [(abs_le.mp hreal).2]
    have hterm : P.referenceLog l z.re ≤ ∑ t ∈ later, P.referenceLog t z.re :=
      Finset.single_le_sum (fun t _ => href t)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩)
    exact (add_le_add hterm le_rfl).trans' hupper
  have hleft : ∀ l : Fin m, i < l →
      ((G.determination sign j).logarithm l z).re ≤ L := fun l hl =>
    hlater j hdom l hl (le_of_lt (lt_trans hji hl))
  have hright : ∀ l : Fin m, i < l →
      ((G.determination sign i).logarithm l z).re ≤ L := fun l hl =>
    hlater i hnext l hl (le_of_lt hl)
  have hpoly := band_logarithm_sub_le_polynomial G
    hdom hnext hB hleft hright hback i le_rfl
  simpa [norm_sub_rev] using hpoly

/-- A background gap no larger than one, after the polynomial factor, keeps
the next real part within the perturbed contour hierarchy. -/
theorem next_scale_re_of_background {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m)
    (h : j.val + 1 < m) (z : ℂ) (hz : z ∈ (G.room sign j).collar)
    {B : ℝ} (hB : 0 ≤ B)
    (hback : ∀ l : Fin m, ⟨j.val + 1, h⟩ ≤ l →
      ‖(G.determination sign j).background z l -
        (G.determination sign ⟨j.val + 1, h⟩).background z l‖ ≤ B)
    (hsmall : B * (1 + flagCoefficientNormSum F * Real.exp
        ((∑ t ∈ Finset.univ.filter (fun t : Fin m => ⟨j.val + 1, h⟩ < t),
            P.referenceLog t z.re) + G.error.value z.re)) ^
          (m - (⟨j.val + 1, h⟩ : Fin m).val) ≤ 1) :
    ((G.determination sign ⟨j.val + 1, h⟩).scale ⟨j.val + 1, h⟩ z).re ≤
      G.error.value z.re * P.joinCost j z.re +
        2 * (B * (1 + flagCoefficientNormSum F *
            Real.exp ((∑ t ∈ Finset.univ.filter (fun t : Fin m => ⟨j.val + 1, h⟩ < t),
              P.referenceLog t z.re) + G.error.value z.re)) ^
          (m - (⟨j.val + 1, h⟩ : Fin m).val)) *
          Real.exp (G.error.value z.re) * P.scale ⟨j.val + 1, h⟩ z.re := by
  let i : Fin m := ⟨j.val + 1, h⟩
  let L := (∑ t ∈ Finset.univ.filter (fun t : Fin m => i < t), P.referenceLog t z.re) +
    G.error.value z.re
  let δ := B * (1 + flagCoefficientNormSum F * Real.exp L) ^ (m - i.val)
  have hδ := next_log_gap_of_background G sign j h z hz hB hback
  have hδ0 : 0 ≤ δ := by
    have hmass : 0 ≤ flagCoefficientNormSum F := by
      unfold flagCoefficientNormSum
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hbase : 0 ≤ 1 + flagCoefficientNormSum F * Real.exp L := by
      have hexp : 0 ≤ Real.exp L := (Real.exp_pos L).le
      nlinarith
    exact mul_nonneg hB (pow_nonneg hbase _)
  have hδ1 : δ ≤ 1 := hsmall
  have hji : j < i := by
    rw [Fin.lt_def]
    exact Nat.lt_succ_self j.val
  have hgap : ‖(G.determination sign i).logarithm i z -
      (G.determination sign j).logarithm i z‖ ≤ δ := hδ
  simpa [δ, L, mul_assoc] using
    child_scale_re_le_parent_of_log_gap G sign j i hji z hz hδ0 hδ1 hgap

/-- On an ordered reference ray, with vanishing error at most one, a
background gap adds one exponential multiple of that gap to the parent
contour bound for the next band's own real part. -/
theorem exists_ordered_next_scale_bound {m k : ℕ} (F : FlagSignature m k) :
    ∃ D : ℝ, 0 < D ∧ ∀ (P : FreePath F) (G : AngularGeometry P) (sign : Bool)
      (j : Fin m) (h : j.val + 1 < m) (z : ℂ) (B : ℝ),
      z ∈ (G.room sign j).collar →
      Antitone (fun t : Fin m => P.referenceLog t z.re) →
      G.error.value z.re ≤ 1 →
      0 ≤ B →
      (∀ l : Fin m, ⟨j.val + 1, h⟩ ≤ l →
        ‖(G.determination sign j).background z l -
          (G.determination sign ⟨j.val + 1, h⟩).background z l‖ ≤ B) →
      ((G.determination sign ⟨j.val + 1, h⟩).scale ⟨j.val + 1, h⟩ z).re ≤
        G.error.value z.re * P.joinCost j z.re +
          Real.exp (D * P.referenceLog ⟨j.val + 1, h⟩ z.re) * B := by
  obtain ⟨D, hD, hmul⟩ := exists_band_difference_multiplier F
  refine ⟨D, hD, ?_⟩
  intro P G sign j h z B hz horder herr hB hback
  let i : Fin m := ⟨j.val + 1, h⟩
  have hdom : z ∈ (G.room sign j).domain := hz.1
  have hnext : z ∈ (G.room sign i).domain :=
    G.fringe_overlap sign j h (BandRoom.collar_subset_fringe _ hz)
  have hji : j < i := by
    rw [Fin.lt_def]
    exact Nat.lt_succ_self j.val
  have hspan : i.val ≤ i.val + 1 := Nat.le_succ _
  obtain ⟨_, hscale⟩ := hmul P G sign sign j i i i i z B
    hdom hnext hji.le le_rfl hspan le_rfl horder herr hB hback
  have hdiff : ‖(G.determination sign i).scale i z -
      (G.determination sign j).scale i z‖ ≤
      Real.exp (D * P.referenceLog i z.re) * B := by
    simpa [norm_sub_rev] using hscale le_rfl
  have hparent := G.later_join_cost sign j i z hji hz
  have hsplit : ((G.determination sign i).scale i z).re ≤
      |((G.determination sign j).scale i z).re| +
        ‖(G.determination sign i).scale i z -
          (G.determination sign j).scale i z‖ := by
    calc
      ((G.determination sign i).scale i z).re
          = (((G.determination sign j).scale i z) +
              ((G.determination sign i).scale i z -
                (G.determination sign j).scale i z)).re := by
            congr 1
            exact (add_sub_cancel _ _).symm
      _ = ((G.determination sign j).scale i z).re +
            ((G.determination sign i).scale i z -
              (G.determination sign j).scale i z).re := by
          rw [Complex.add_re]
      _ ≤ |((G.determination sign j).scale i z).re| +
            |((G.determination sign i).scale i z -
              (G.determination sign j).scale i z).re| :=
          add_le_add (le_abs_self _) (le_abs_self _)
      _ ≤ |((G.determination sign j).scale i z).re| +
            ‖(G.determination sign i).scale i z -
              (G.determination sign j).scale i z‖ :=
          add_le_add le_rfl (Complex.abs_re_le_norm _)
  calc ((G.determination sign i).scale i z).re
      ≤ |((G.determination sign j).scale i z).re| +
          ‖(G.determination sign i).scale i z -
            (G.determination sign j).scale i z‖ := hsplit
    _ ≤ G.error.value z.re * P.joinCost j z.re +
          ‖(G.determination sign i).scale i z -
            (G.determination sign j).scale i z‖ :=
        add_le_add hparent le_rfl
    _ ≤ G.error.value z.re * P.joinCost j z.re +
          Real.exp (D * P.referenceLog i z.re) * B :=
        add_le_add le_rfl hdiff

/-- A selected packet's background join supplies the ordered gap. Far enough
on the existing comparisons, the next real part is the parent contour bound
plus one exponential in the next reference logarithm times the join decay. -/
theorem exists_next_scale_re_of_packet_background
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (hp : p.val + 1 < m) :
    ∃ (gap : ℝ) (far : CoupledFarThreshold G.coupled),
      0 < gap ∧
      (∀ u, far.threshold.Ready G.test.path u →
        G.control.far.threshold.Ready G.test.path u) ∧
      ∀ (sign : Bool) (z : ℂ),
        z ∈ (G.test.geometry.room sign p).collar →
        far.threshold.Ready G.test.path z.re →
        G.test.geometry.error.value z.re ≤ 1 ∧
          Antitone (fun t : Fin m => G.test.path.referenceLog t z.re) ∧
          ((G.test.geometry.determination sign ⟨p.val + 1, hp⟩).scale
              ⟨p.val + 1, hp⟩ z).re ≤
            G.test.geometry.error.value z.re * G.test.path.joinCost p z.re +
              Real.exp (gap * G.test.path.referenceLog ⟨p.val + 1, hp⟩ z.re) *
                G.coupled.bounds.constant *
                Real.exp (-G.coupled.bounds.joinPrecision *
                  G.test.path.joinCost p z.re) := by
  obtain ⟨gap, hgap, hbound⟩ := exists_ordered_next_scale_bound F
  obtain ⟨base, hbase, herror⟩ :=
    exists_coupled_threshold_error_and_height G.control.far zero_lt_one
  let far := enlargeCoupledFarThreshold base 1
  refine ⟨gap, far, hgap, ?_, ?_⟩
  · intro u hready
    exact hbase () u (raiseComparisonThreshold_ready_base hready)
  · intro sign z hz hready
    let B := G.coupled.bounds.constant * Real.exp
      (-G.coupled.bounds.joinPrecision * G.test.path.joinCost p z.re)
    have hreadyBase : base.threshold.Ready G.test.path z.re :=
      raiseComparisonThreshold_ready_base hready
    have horder := referenceLog_antitone_of_enlarged_ready base zero_le_one hready
    have hstart := path_start_lt_of_band_mem G.test.geometry hz.1
    have hcs : G.test.geometry.commonStart < z.re := by
      simpa only [G.test.geometry.common_start] using hz.1.1
    have herr : G.test.geometry.error.value z.re ≤ 1 :=
      (herror () z.re hreadyBase hcs).1
    have hpacket : G.coupled.bounds.threshold.Ready G.test.path z.re :=
      G.control.far.packet_ready () z.re (hbase () z.re hreadyBase)
    have hB : 0 ≤ B :=
      mul_nonneg G.coupled.bounds.constant_positive.le (Real.exp_pos _).le
    have hnext : z ∈ (G.test.geometry.room sign ⟨p.val + 1, hp⟩).domain :=
      G.test.geometry.fringe_overlap sign p hp (BandRoom.collar_subset_fringe _ hz)
    have hback : ∀ l : Fin m, ⟨p.val + 1, hp⟩ ≤ l →
        ‖(G.test.geometry.determination sign p).background z l -
          (G.test.geometry.determination sign ⟨p.val + 1, hp⟩).background z l‖ ≤
        B := by
      intro l _
      have hjoin := G.coupled.bounds.background_join () sign p hp l z hz hpacket
      rw [(G.evaluation ()).background_identity sign p l z hz.1,
        (G.evaluation ()).background_identity sign ⟨p.val + 1, hp⟩ l z hnext] at hjoin
      exact hjoin
    refine ⟨herr, horder, ?_⟩
    simpa [B, mul_assoc] using
      hbound G.test.path G.test.geometry sign p hp z B hz horder herr hB hback

/-- Join damping absorbs the reference-logarithm factor. The next real part
stays within the parent contour bound plus twice the packet constant times
`exp(-u)`. -/
theorem exists_next_scale_re_join_decay
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (hp : p.val + 1 < m) :
    ∃ far : CoupledFarThreshold G.coupled,
      (∀ u, far.threshold.Ready G.test.path u →
        G.control.far.threshold.Ready G.test.path u) ∧
      ∀ (sign : Bool) (z : ℂ),
        z ∈ (G.test.geometry.room sign p).collar →
        far.threshold.Ready G.test.path z.re →
        ((G.test.geometry.determination sign ⟨p.val + 1, hp⟩).scale
            ⟨p.val + 1, hp⟩ z).re ≤
          G.test.geometry.error.value z.re * G.test.path.joinCost p z.re +
            2 * G.coupled.bounds.constant * Real.exp (-z.re) := by
  obtain ⟨gap, packetFar, hgap, hpacketBack, hpacket⟩ :=
    exists_next_scale_re_of_packet_background G hp
  obtain ⟨far, hfarBack, hdamp⟩ :=
    exists_join_damping_threshold G.coupled G.control packetFar hgap.le
  refine ⟨far, ?_, ?_⟩
  · intro u hready
    exact hpacketBack u (hfarBack () u hready)
  · intro sign z hz hready
    obtain ⟨_, horder, hscale⟩ := hpacket sign z hz (hfarBack () z.re hready)
    let next : Fin m := ⟨p.val + 1, hp⟩
    let P := G.test.path
    let J := P.joinCost p z.re
    have hstart := path_start_lt_of_band_mem G.test.geometry hz.1
    have hcs : G.test.geometry.commonStart < z.re := by
      simpa only [G.test.geometry.common_start] using hz.1.1
    have hle : p ≤ next := by
      rw [Fin.le_def]
      exact Nat.le_succ p.val
    have href : P.referenceLog next z.re ≤ P.referenceLog p z.re := horder hle
    have hJ : 0 ≤ J := div_nonneg (Real.exp_pos _).le
      ((G.test.geometry.rates_positive sign p z.re hz.1.1).le)
    have hloss : 0 ≤ G.control.cutoffLoss.value z.re :=
      G.control.cutoffLoss.nonnegative z.re
    have hspan : gap * P.referenceLog next z.re -
        G.coupled.bounds.joinPrecision * J ≤
        gap * P.referenceLog p z.re - G.coupled.bounds.joinPrecision * J +
          G.control.cutoffLoss.value z.re * J := by
      have hlog : gap * P.referenceLog next z.re ≤ gap * P.referenceLog p z.re :=
        mul_le_mul_of_nonneg_left href hgap.le
      have hpos : 0 ≤ G.control.cutoffLoss.value z.re * J := mul_nonneg hloss hJ
      linarith
    have hdamped := hdamp () p z.re le_rfl hready hcs
    have hC : 0 ≤ G.coupled.bounds.constant := G.coupled.bounds.constant_positive.le
    have hprod : Real.exp (gap * P.referenceLog next z.re) *
        Real.exp (-G.coupled.bounds.joinPrecision * J) =
        Real.exp (gap * P.referenceLog next z.re -
          G.coupled.bounds.joinPrecision * J) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hmul : Real.exp (gap * P.referenceLog next z.re) *
        G.coupled.bounds.constant *
        Real.exp (-G.coupled.bounds.joinPrecision * J) ≤
        2 * G.coupled.bounds.constant * Real.exp (-z.re) := by
      calc
        Real.exp (gap * P.referenceLog next z.re) * G.coupled.bounds.constant *
            Real.exp (-G.coupled.bounds.joinPrecision * J)
            = G.coupled.bounds.constant *
              (Real.exp (gap * P.referenceLog next z.re) *
                Real.exp (-G.coupled.bounds.joinPrecision * J)) := by ring
        _ = G.coupled.bounds.constant *
              Real.exp (gap * P.referenceLog next z.re -
                G.coupled.bounds.joinPrecision * J) := by rw [hprod]
        _ ≤ G.coupled.bounds.constant *
              Real.exp (gap * P.referenceLog p z.re -
                G.coupled.bounds.joinPrecision * J +
                G.control.cutoffLoss.value z.re * J) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hspan) hC
        _ ≤ G.coupled.bounds.constant * (2 * Real.exp (-z.re)) :=
            mul_le_mul_of_nonneg_left hdamped hC
        _ = 2 * G.coupled.bounds.constant * Real.exp (-z.re) := by ring
    calc ((G.test.geometry.determination sign next).scale next z).re
        ≤ G.test.geometry.error.value z.re * J +
            Real.exp (gap * P.referenceLog next z.re) *
              G.coupled.bounds.constant *
              Real.exp (-G.coupled.bounds.joinPrecision * J) := hscale
      _ ≤ G.test.geometry.error.value z.re * J +
            2 * G.coupled.bounds.constant * Real.exp (-z.re) :=
          add_le_add le_rfl hmul

/-- Every positive multiple of the parent join cost dominates the next real
part far enough along the existing comparisons. -/
theorem exists_next_scale_re_le_multiple
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (hp : p.val + 1 < m)
    {η : ℝ} (hη : 0 < η) :
    ∃ far : CoupledFarThreshold G.coupled,
      (∀ u, far.threshold.Ready G.test.path u →
        G.control.far.threshold.Ready G.test.path u) ∧
      ∀ (sign : Bool) (z : ℂ),
        z ∈ (G.test.geometry.room sign p).collar →
        far.threshold.Ready G.test.path z.re →
        ((G.test.geometry.determination sign ⟨p.val + 1, hp⟩).scale
            ⟨p.val + 1, hp⟩ z).re ≤
          η * G.test.path.joinCost p z.re := by
  obtain ⟨decayFar, hdecayBack, hdecay⟩ := exists_next_scale_re_join_decay G hp
  have hδ : 0 < min (η / 2) 1 := lt_min (half_pos hη) zero_lt_one
  obtain ⟨errFar, herrBack, herr⟩ :=
    exists_coupled_threshold_error_and_height decayFar hδ
  obtain ⟨costFar, _, hcost⟩ :=
    exists_joinCost_reference_threshold G.coupled G.control zero_lt_one
  let K := 4 * G.coupled.bounds.constant / η
  have hK : 0 < K := div_pos (mul_pos (by norm_num) G.coupled.bounds.constant_positive) hη
  let U := Real.log (max K 1)
  let combined := combineCoupledFarThreshold errFar costFar
  let far := enlargeCoupledFarThreshold combined (Real.exp U)
  refine ⟨far, ?_, ?_⟩
  · intro u hready
    exact hdecayBack u (herrBack () u
      ((combineCoupledFarThreshold_ready
        (raiseComparisonThreshold_ready_base hready)).1))
  · intro sign z hz hready
    have hboth := combineCoupledFarThreshold_ready
      (raiseComparisonThreshold_ready_base hready)
    have hstart := path_start_lt_of_band_mem G.test.geometry hz.1
    have hcs : G.test.geometry.commonStart < z.re := by
      simpa only [G.test.geometry.common_start] using hz.1.1
    have herrη : G.test.geometry.error.value z.re ≤ η / 2 :=
      ((herr () z.re hboth.1 hcs).1).trans (min_le_left _ _)
    have hdec := hdecay sign z hz (herrBack () z.re hboth.1)
    let J := G.test.path.joinCost p z.re
    have hJ : 0 ≤ J := div_nonneg (Real.exp_pos _).le
      ((G.test.geometry.rates_positive sign p z.re hz.1.1).le)
    have hclock : Real.exp U ≤
        G.test.path.referenceLog G.test.path.smallestNode z.re := by
      obtain ⟨e, he, hexpr⟩ := G.family.logarithm_comparisons G.test.path.smallestNode
      have hlevel := raiseComparisonThreshold_level hready he
      rw [hexpr] at hlevel
      exact hlevel
    have hu : U ≤ z.re := by
      have hsmall := G.test.path.smallest_log z.re hstart
      rw [hsmall] at hclock
      exact (Real.exp_le_exp).mp hclock
    have hmax : max K 1 ≤ Real.exp z.re := by
      have hlog : Real.exp U = max K 1 :=
        Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      rw [← hlog]
      exact Real.exp_le_exp.mpr hu
    have hone : K * Real.exp (-z.re) ≤ 1 := by
      have hden : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      calc
        K * Real.exp (-z.re) = K / Real.exp z.re := by
          rw [Real.exp_neg, div_eq_mul_inv]
        _ ≤ K / max K 1 := div_le_div_of_nonneg_left hK.le hden hmax
        _ ≤ 1 := by
          rw [div_le_one hden]
          exact le_max_left _ _
    have href := exp_le_referenceLog_of_enlarged_ready combined
      (Real.exp_pos U).le hready hstart p
    have hcostOne : Real.exp (G.test.path.referenceLog p z.re / 2) ≤ J := by
      simpa using hcost () p z.re hboth.2 hcs
    have hJbig : Real.exp (Real.exp z.re / 2) ≤ J := by
      have hhalf : Real.exp z.re / 2 ≤ G.test.path.referenceLog p z.re / 2 := by
        linarith
      exact (Real.exp_le_exp.mpr hhalf).trans hcostOne
    have htail : K * Real.exp (-z.re) ≤ J :=
      hone.trans ((Real.one_le_exp (by positivity : (0 : ℝ) ≤ Real.exp z.re / 2)).trans hJbig)
    have hident : (η / 2) * (K * Real.exp (-z.re)) =
        2 * G.coupled.bounds.constant * Real.exp (-z.re) := by
      dsimp only [K]
      have hη0 : η ≠ 0 := ne_of_gt hη
      field_simp [hη0]
      ring
    have habsorb : 2 * G.coupled.bounds.constant * Real.exp (-z.re) ≤
        (η / 2) * J := by
      rw [← hident]
      exact mul_le_mul_of_nonneg_left htail (by linarith)
    have herrorJ : G.test.geometry.error.value z.re * J ≤ (η / 2) * J :=
      mul_le_mul_of_nonneg_right herrη hJ
    calc ((G.test.geometry.determination sign ⟨p.val + 1, hp⟩).scale
          ⟨p.val + 1, hp⟩ z).re
        ≤ G.test.geometry.error.value z.re * J +
            2 * G.coupled.bounds.constant * Real.exp (-z.re) := hdec
      _ ≤ (η / 2) * J + (η / 2) * J := add_le_add herrorJ habsorb
      _ = η * J := by ring

/-- A requested raw jet of the next band, read on the parent collar, has
logarithmic norm at most an arbitrary multiple of the parent join cost plus
the fixed entering constant. Source: 03-separation.tex:149–154,1096–1098. -/
theorem exists_later_raw_logPlus_le
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (hp : p.val + 1 < m)
    {η : ℝ} (hη : 0 < η) :
    ∃ far : CoupledFarThreshold G.coupled,
      (∀ u, far.threshold.Ready G.test.path u →
        G.control.far.threshold.Ready G.test.path u) ∧
      ∀ (sign : Bool) (α : Space (p.val + 1))
        (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ),
        (sign, ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc, α⟩) ∈ G.request.labels →
        word ∈ G.request.derivatives →
        z ∈ (G.test.geometry.room sign p).collar →
        far.threshold.Ready G.test.path z.re →
        logPlusNorm (((G.evaluation ()).raw sign
            ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc, α⟩).jet word z) ≤
          η * G.test.path.joinCost p z.re +
            G.coupled.bounds.constant *
              G.test.path.enteringExceptional ⟨p.val + 1, hp⟩ := by
  let ratio := η / G.coupled.bounds.constant
  have hratio : 0 < ratio := div_pos hη G.coupled.bounds.constant_positive
  obtain ⟨base, hback, hscale⟩ := exists_next_scale_re_le_multiple G hp hratio
  obtain ⟨far, ready, floor⟩ := exists_coupled_threshold_real_floor base
    (G.test.workingAnchor - G.request.backstep)
  refine ⟨far, fun u hu => hback u (ready () u hu), ?_⟩
  intro sign α word z hlabel hword hz hready
  have hdom : z ∈ (G.test.geometry.room sign ⟨p.val + 1, hp⟩).belowSide :=
    ⟨(collar_inward_next G.test.geometry hp hz).1,
      (collar_inward_next G.test.geometry hp hz).2.2.le⟩
  have hw : G.test.InWindow G.coupled.bounds.threshold z.re :=
    ⟨(floor () z.re (path_start_lt_of_band_mem G.test.geometry hz.1).le hready).le,
      far.packet_ready () z.re hready⟩
  have hgrowth := G.coupled.bounds.raw_growth () sign ⟨p.val + 1, hp⟩ α word hword z
    ⟨⟨hdom, hw⟩, Or.inl ⟨_, _, rfl, hlabel, hdom⟩⟩
  let J := G.test.path.joinCost p z.re
  have hre := hscale sign z hz (ready () z.re hready)
  have hC : 0 ≤ G.coupled.bounds.constant := G.coupled.bounds.constant_positive.le
  have hstep : G.coupled.bounds.constant *
      ((G.test.geometry.determination sign ⟨p.val + 1, hp⟩).scale
        ⟨p.val + 1, hp⟩ z).re ≤
      G.coupled.bounds.constant * (ratio * J) :=
    mul_le_mul_of_nonneg_left (by simpa [J] using hre) hC
  have hident : G.coupled.bounds.constant * (ratio * J) = η * J := by
    dsimp only [ratio]
    have hC0 : G.coupled.bounds.constant ≠ 0 :=
      ne_of_gt G.coupled.bounds.constant_positive
    field_simp [hC0]
  calc
    logPlusNorm (((G.evaluation ()).raw sign
        ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc, α⟩).jet word z) ≤
        G.coupled.bounds.constant *
          ((G.test.geometry.determination sign ⟨p.val + 1, hp⟩).scale
            ⟨p.val + 1, hp⟩ z).re +
          G.coupled.bounds.constant *
            G.test.path.enteringExceptional ⟨p.val + 1, hp⟩ := hgrowth
    _ ≤ G.coupled.bounds.constant * (ratio * J) +
          G.coupled.bounds.constant *
            G.test.path.enteringExceptional ⟨p.val + 1, hp⟩ :=
        add_le_add hstep le_rfl
    _ = η * J +
          G.coupled.bounds.constant *
            G.test.path.enteringExceptional ⟨p.val + 1, hp⟩ := by rw [hident]

/-- The same raw jet is at most the entering constant times an arbitrary
exponential of the parent join cost. -/
theorem exists_later_raw_norm_le
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (hp : p.val + 1 < m)
    {η : ℝ} (hη : 0 < η) :
    ∃ far : CoupledFarThreshold G.coupled,
      (∀ u, far.threshold.Ready G.test.path u →
        G.control.far.threshold.Ready G.test.path u) ∧
      ∀ (sign : Bool) (α : Space (p.val + 1))
        (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ),
        (sign, ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc, α⟩) ∈ G.request.labels →
        word ∈ G.request.derivatives →
        z ∈ (G.test.geometry.room sign p).collar →
        far.threshold.Ready G.test.path z.re →
        ‖((G.evaluation ()).raw sign
            ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc, α⟩).jet word z‖ ≤
          Real.exp (G.coupled.bounds.constant *
              G.test.path.enteringExceptional ⟨p.val + 1, hp⟩) *
            Real.exp (η * G.test.path.joinCost p z.re) := by
  obtain ⟨far, hback, hlog⟩ := exists_later_raw_logPlus_le G hp hη
  refine ⟨far, hback, ?_⟩
  intro sign α word z hlabel hword hz hready
  have hbound := hlog sign α word z hlabel hword hz hready
  have hnorm := norm_le_exp_of_logPlusNorm_le hbound
  have hsplit : Real.exp (η * G.test.path.joinCost p z.re +
        G.coupled.bounds.constant *
          G.test.path.enteringExceptional ⟨p.val + 1, hp⟩) =
      Real.exp (G.coupled.bounds.constant *
          G.test.path.enteringExceptional ⟨p.val + 1, hp⟩) *
        Real.exp (η * G.test.path.joinCost p z.re) := by
    rw [Real.exp_add, mul_comm]
  rw [hsplit] at hnorm
  exact hnorm

/-- On a thin parent collar, a nonpositive gap in the parent scale multiplies
a next-band raw jet by a factor that still carries only the fixed entering
constant. Thinness stays an explicit hypothesis. -/
theorem exists_later_raw_gap_on_thin_collar
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (hp : p.val + 1 < m)
    {η : ℝ} (hη : 0 < η) :
    ∃ far : CoupledFarThreshold G.coupled,
      (∀ u, far.threshold.Ready G.test.path u →
        G.control.far.threshold.Ready G.test.path u) ∧
      ∀ (sign : Bool) (α : Space (p.val + 1))
        (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) (gap : ℝ),
        (sign, ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc, α⟩) ∈ G.request.labels →
        word ∈ G.request.derivatives →
        z ∈ (G.test.geometry.room sign p).collar →
        far.threshold.Ready G.test.path z.re →
        (1 + G.test.geometry.error.value z.re) * G.test.path.rate p z.re *
            (G.test.geometry.room sign p).collarWidth z.re ≤
          G.test.geometry.epsilon p / (2 * G.test.path.rate p z.re) →
        gap ≤ 0 →
        ‖Complex.exp ((gap : ℂ) *
            (G.test.geometry.determination sign p).scale p z) *
          ((G.evaluation ()).raw sign
            ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc, α⟩).jet word z‖ ≤
          Real.exp (G.coupled.bounds.constant *
              G.test.path.enteringExceptional ⟨p.val + 1, hp⟩) *
            Real.exp ((gap * (Real.exp (-G.test.geometry.error.value z.re) *
                G.test.geometry.epsilon p / 2) + η) *
              G.test.path.joinCost p z.re) := by
  obtain ⟨far, hback, hnorm⟩ := exists_later_raw_norm_le G hp hη
  refine ⟨far, hback, ?_⟩
  intro sign α word z gap hlabel hword hz hready hthin hgap
  have hraw := hnorm sign α word z hlabel hword hz hready
  have hmul := thin_collar_negative_gap_mul G.test.geometry sign p z hz hthin gap hgap
    (((G.evaluation ()).raw sign ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc, α⟩).jet word z)
  set J := G.test.path.joinCost p z.re
  set margin := Real.exp (-G.test.geometry.error.value z.re) *
    G.test.geometry.epsilon p / 2
  have hexp : gap * margin * J + η * J = (gap * margin + η) * J := by
    rw [add_mul]
  have hpre : 0 ≤ Real.exp (gap * margin * J) := (Real.exp_pos _).le
  have hprod : Real.exp (gap * margin * J) *
      (Real.exp (G.coupled.bounds.constant *
          G.test.path.enteringExceptional ⟨p.val + 1, hp⟩) *
        Real.exp (η * J)) =
      Real.exp (G.coupled.bounds.constant *
          G.test.path.enteringExceptional ⟨p.val + 1, hp⟩) *
        Real.exp ((gap * margin + η) * J) := by
    rw [mul_left_comm, ← Real.exp_add, hexp]
  calc
    ‖Complex.exp ((gap : ℂ) * (G.test.geometry.determination sign p).scale p z) *
        ((G.evaluation ()).raw sign ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc, α⟩).jet word z‖ ≤
        Real.exp (gap * margin * J) *
          ‖((G.evaluation ()).raw sign ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc, α⟩).jet word z‖ :=
        hmul
    _ ≤ Real.exp (gap * margin * J) *
          (Real.exp (G.coupled.bounds.constant *
              G.test.path.enteringExceptional ⟨p.val + 1, hp⟩) *
            Real.exp (η * J)) :=
        mul_le_mul_of_nonneg_left hraw hpre
    _ = Real.exp (G.coupled.bounds.constant *
            G.test.path.enteringExceptional ⟨p.val + 1, hp⟩) *
          Real.exp ((gap * margin + η) * J) := hprod

/-- A strictly negative parent gap decays a next-band raw jet by a positive
multiple of the parent join cost, up to the fixed entering constant, once the
collar is thin and the vanishing error is at most one. -/
theorem exists_later_raw_negative_gap_decay
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (hp : p.val + 1 < m)
    {gap : ℝ} (hgap : gap < 0) :
    ∃ precision : ℝ, 0 < precision ∧
      ∃ far : CoupledFarThreshold G.coupled,
        (∀ u, far.threshold.Ready G.test.path u →
          G.control.far.threshold.Ready G.test.path u) ∧
        ∀ (sign : Bool) (α : Space (p.val + 1))
          (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ),
          (sign, ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc, α⟩) ∈ G.request.labels →
          word ∈ G.request.derivatives →
          z ∈ (G.test.geometry.room sign p).collar →
          far.threshold.Ready G.test.path z.re →
          (1 + G.test.geometry.error.value z.re) * G.test.path.rate p z.re *
              (G.test.geometry.room sign p).collarWidth z.re ≤
            G.test.geometry.epsilon p / (2 * G.test.path.rate p z.re) →
          ‖Complex.exp ((gap : ℂ) *
              (G.test.geometry.determination sign p).scale p z) *
            ((G.evaluation ()).raw sign
              ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc, α⟩).jet word z‖ ≤
            Real.exp (G.coupled.bounds.constant *
                G.test.path.enteringExceptional ⟨p.val + 1, hp⟩) *
              Real.exp (-precision * G.test.path.joinCost p z.re) := by
  let margin0 := Real.exp (-(1 : ℝ)) * G.test.geometry.epsilon p / 2
  have hmargin0 : 0 < margin0 :=
    div_pos (mul_pos (Real.exp_pos _) (G.test.geometry.epsilon_positive p))
      (by norm_num : (0 : ℝ) < 2)
  let η := -gap * margin0 / 2
  have hη : 0 < η :=
    div_pos (mul_pos (neg_pos.mpr hgap) hmargin0) (by norm_num : (0 : ℝ) < 2)
  obtain ⟨gapFar, hgapBack, hbound⟩ := exists_later_raw_gap_on_thin_collar G hp hη
  obtain ⟨far, herrBack, herr⟩ :=
    exists_coupled_threshold_error_and_height gapFar zero_lt_one
  refine ⟨η, hη, far, ?_, ?_⟩
  · intro u hready
    exact hgapBack u (herrBack () u hready)
  · intro sign α word z hlabel hword hz hready hthin
    have hstart := path_start_lt_of_band_mem G.test.geometry hz.1
    have hcs : G.test.geometry.commonStart < z.re := by
      simpa only [G.test.geometry.common_start] using hz.1.1
    have hgapReady := herrBack () z.re hready
    have hpoint := hbound sign α word z gap hlabel hword hz hgapReady hthin hgap.le
    have herr1 : G.test.geometry.error.value z.re ≤ 1 := (herr () z.re hready hcs).1
    set actual := Real.exp (-G.test.geometry.error.value z.re) *
      G.test.geometry.epsilon p / 2
    set J := G.test.path.joinCost p z.re
    have hexp : Real.exp (-(1 : ℝ)) ≤
        Real.exp (-G.test.geometry.error.value z.re) :=
      Real.exp_le_exp.mpr (by linarith)
    have hactual : margin0 ≤ actual :=
      (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
        (mul_le_mul_of_nonneg_right hexp (G.test.geometry.epsilon_positive p).le)
    have hrev : gap * actual ≤ gap * margin0 :=
      mul_le_mul_of_nonpos_left hactual hgap.le
    have hhalf : gap * margin0 / 2 = -η := by
      dsimp only [η]
      ring
    have hsum : gap * actual + η ≤ -η := by
      linarith
    have hJ : 0 ≤ J := div_nonneg (Real.exp_pos _).le
      ((G.test.geometry.rates_positive sign p z.re hz.1.1).le)
    have hcoeff : (gap * actual + η) * J ≤ -η * J :=
      mul_le_mul_of_nonneg_right hsum hJ
    have hpre : 0 ≤ Real.exp (G.coupled.bounds.constant *
        G.test.path.enteringExceptional ⟨p.val + 1, hp⟩) := (Real.exp_pos _).le
    calc
      ‖Complex.exp ((gap : ℂ) * (G.test.geometry.determination sign p).scale p z) *
          ((G.evaluation ()).raw sign
            ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc, α⟩).jet word z‖ ≤
          Real.exp (G.coupled.bounds.constant *
              G.test.path.enteringExceptional ⟨p.val + 1, hp⟩) *
            Real.exp ((gap * actual + η) * J) := hpoint
      _ ≤ Real.exp (G.coupled.bounds.constant *
              G.test.path.enteringExceptional ⟨p.val + 1, hp⟩) *
            Real.exp (-η * J) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcoeff) hpre

/-- One later child, with positive exponent gap `t - a`, decays on a thin
parent collar. The label is the child of the current prefix.
Source: 03-separation.tex:132–147,1092–1104. -/
theorem exists_later_child_raw_decay
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (hp : p.val + 1 < m)
    {a t : ℝ} (ht : a < t) (α : Space p.val) :
    ∃ precision : ℝ, 0 < precision ∧
      ∃ far : CoupledFarThreshold G.coupled,
        (∀ u, far.threshold.Ready G.test.path u →
          G.control.far.threshold.Ready G.test.path u) ∧
        ∀ (sign : Bool) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ),
          (sign, PacketLabel.child p α t) ∈ G.request.labels →
          word ∈ G.request.derivatives →
          z ∈ (G.test.geometry.room sign p).collar →
          far.threshold.Ready G.test.path z.re →
          (1 + G.test.geometry.error.value z.re) * G.test.path.rate p z.re *
              (G.test.geometry.room sign p).collarWidth z.re ≤
            G.test.geometry.epsilon p / (2 * G.test.path.rate p z.re) →
          ‖Complex.exp (((a - t) : ℂ) *
              (G.test.geometry.determination sign p).scale p z) *
            ((G.evaluation ()).raw sign (PacketLabel.child p α t)).jet word z‖ ≤
            Real.exp (G.coupled.bounds.constant *
                G.test.path.enteringExceptional ⟨p.val + 1, hp⟩) *
              Real.exp (-precision * G.test.path.joinCost p z.re) := by
  have hgap : a - t < 0 := by linarith
  obtain ⟨precision, hprec, far, hback, hdecay⟩ :=
    exists_later_raw_negative_gap_decay G hp hgap
  refine ⟨precision, hprec, far, hback, ?_⟩
  intro sign word z hlabel hword hz hready hthin
  rw [← Complex.ofReal_sub]
  exact hdecay sign (Fin.snoc α t) word z hlabel hword hz hready hthin

/-- One later term of the selected transition decays on a thin parent collar.
The scalar is the factor produced by subtracting the scaled transition from
the isolation formula, for an exponent strictly above the selected child.
Source: 03-separation.tex:132–147,1092–1104. -/
theorem exists_later_transition_term_decay
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (hp : p.val + 1 < m)
    {a t : ℝ} (ht : a < t) :
    ∃ precision : ℝ, 0 < precision ∧
      ∃ far : CoupledFarThreshold G.coupled,
        (∀ u, far.threshold.Ready G.test.path u →
          G.control.far.threshold.Ready G.test.path u) ∧
        ∀ (sign : Bool) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ),
          (sign, PacketLabel.child p (prefixCoefficients ell p) t) ∈
              G.request.labels →
          word ∈ G.request.derivatives →
          z ∈ (G.test.geometry.room sign p).collar →
          far.threshold.Ready G.test.path z.re →
          (1 + G.test.geometry.error.value z.re) * G.test.path.rate p z.re *
              (G.test.geometry.room sign p).collarWidth z.re ≤
            G.test.geometry.epsilon p / (2 * G.test.path.rate p z.re) →
          ‖Complex.exp (((a - t : ℝ) : ℂ) *
              (G.test.geometry.determination sign p).scale p z) *
            ((G.evaluation ()).raw sign
              (PacketLabel.child p (prefixCoefficients ell p) t)).jet word z‖ ≤
            Real.exp (G.coupled.bounds.constant *
                G.test.path.enteringExceptional ⟨p.val + 1, hp⟩) *
              Real.exp (-precision * G.test.path.joinCost p z.re) := by
  obtain ⟨precision, hprec, far, hback, hdecay⟩ :=
    exists_later_child_raw_decay G hp ht (prefixCoefficients ell p)
  refine ⟨precision, hprec, far, hback, ?_⟩
  intro sign word z hlabel hword hz hready hthin
  rw [Complex.ofReal_sub]
  exact hdecay sign word z hlabel hword hz hready hthin

/-- A finite sum of later transition terms decays on one thin parent collar.
Every exponent lies strictly above the selected child. The common precision
is no larger than each individual gap, and earlier children are not included.
Source: 03-separation.tex:132–147,1080–1104. -/
theorem exists_later_transition_sum_decay
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (hp : p.val + 1 < m)
    {a : ℝ} (later : List ℝ) (hlater : ∀ t ∈ later, a < t) :
    ∃ precision : ℝ, 0 < precision ∧
      ∃ far : CoupledFarThreshold G.coupled,
        (∀ u, far.threshold.Ready G.test.path u →
          G.control.far.threshold.Ready G.test.path u) ∧
        ∀ (sign : Bool) (z : ℂ),
          (∀ t ∈ later,
            (sign, PacketLabel.child p (prefixCoefficients ell p) t) ∈
              G.request.labels) →
          z ∈ (G.test.geometry.room sign p).collar →
          far.threshold.Ready G.test.path z.re →
          (1 + G.test.geometry.error.value z.re) * G.test.path.rate p z.re *
              (G.test.geometry.room sign p).collarWidth z.re ≤
            G.test.geometry.epsilon p / (2 * G.test.path.rate p z.re) →
          ((later.map fun t =>
            ‖Complex.exp (((a - t : ℝ) : ℂ) *
                (G.test.geometry.determination sign p).scale p z) *
              ((G.evaluation ()).raw sign
                (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z‖).sum) ≤
            (later.length : ℝ) *
              Real.exp (G.coupled.bounds.constant *
                G.test.path.enteringExceptional ⟨p.val + 1, hp⟩) *
              Real.exp (-precision * G.test.path.joinCost p z.re) := by
  suffices
      ∀ later : List ℝ, (∀ t ∈ later, a < t) →
        ∃ precision : ℝ, 0 < precision ∧
          ∃ far : CoupledFarThreshold G.coupled,
            (∀ u, far.threshold.Ready G.test.path u →
              G.control.far.threshold.Ready G.test.path u) ∧
            ∀ (sign : Bool) (z : ℂ),
              (∀ t ∈ later,
                (sign, PacketLabel.child p (prefixCoefficients ell p) t) ∈
                  G.request.labels) →
              z ∈ (G.test.geometry.room sign p).collar →
              far.threshold.Ready G.test.path z.re →
              (1 + G.test.geometry.error.value z.re) * G.test.path.rate p z.re *
                  (G.test.geometry.room sign p).collarWidth z.re ≤
                G.test.geometry.epsilon p / (2 * G.test.path.rate p z.re) →
              ((later.map fun t =>
                ‖Complex.exp (((a - t : ℝ) : ℂ) *
                    (G.test.geometry.determination sign p).scale p z) *
                  ((G.evaluation ()).raw sign
                    (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z‖).sum) ≤
                (later.length : ℝ) *
                  Real.exp (G.coupled.bounds.constant *
                    G.test.path.enteringExceptional ⟨p.val + 1, hp⟩) *
                  Real.exp (-precision * G.test.path.joinCost p z.re)
    from this later hlater
  intro later hlater
  induction later with
  | nil =>
    refine ⟨1, zero_lt_one, G.control.far, fun _ h => h, ?_⟩
    intro _ _ _ _ _ _
    simp
  | cons t ts ih =>
    have ht : a < t := hlater t List.mem_cons_self
    obtain ⟨precT, hprecT, farT, hbackT, hterm⟩ :=
      exists_later_transition_term_decay G hp ht
    obtain ⟨precS, hprecS, farS, _, htail⟩ :=
      ih fun s hs => hlater s (List.mem_cons_of_mem t hs)
    refine ⟨min precT precS, lt_min hprecT hprecS,
      combineCoupledFarThreshold farT farS, ?_, ?_⟩
    · intro u hready
      exact hbackT u (combineCoupledFarThreshold_ready (i := ()) hready).1
    · intro sign z hlabels hz hready hthin
      set scale := (G.test.geometry.determination sign p).scale p z
      set raw := fun (s : ℝ) =>
        ((G.evaluation ()).raw sign
          (PacketLabel.child p (prefixCoefficients ell p) s)).jet [] z
      set A := Real.exp (G.coupled.bounds.constant *
        G.test.path.enteringExceptional ⟨p.val + 1, hp⟩)
      set J := G.test.path.joinCost p z.re
      set E := Real.exp (-(min precT precS) * J)
      have hJ : 0 ≤ J := div_nonneg (Real.exp_pos _).le
        ((G.test.geometry.rates_positive sign p z.re hz.1.1).le)
      have hA : 0 ≤ A := (Real.exp_pos _).le
      have hlen : 0 ≤ (ts.length : ℝ) := Nat.cast_nonneg _
      have hET : Real.exp (-precT * J) ≤ E :=
        Real.exp_le_exp.mpr (by
          have hmul := mul_le_mul_of_nonneg_right (min_le_left precT precS) hJ
          linarith)
      have hES : Real.exp (-precS * J) ≤ E :=
        Real.exp_le_exp.mpr (by
          have hmul := mul_le_mul_of_nonneg_right (min_le_right precT precS) hJ
          linarith)
      have hreadyPair := combineCoupledFarThreshold_ready (i := ()) hready
      have htermE : ‖Complex.exp (((a - t : ℝ) : ℂ) * scale) * raw t‖ ≤ A * E := by
        refine (hterm sign [] z (hlabels t List.mem_cons_self)
          G.control.zeroth hz hreadyPair.1 hthin).trans ?_
        exact mul_le_mul_of_nonneg_left hET hA
      have htailE :
          ((ts.map fun s =>
            ‖Complex.exp (((a - s : ℝ) : ℂ) * scale) * raw s‖).sum) ≤
            (ts.length : ℝ) * A * E := by
        refine (htail sign z (fun s hs => hlabels s (List.mem_cons_of_mem t hs))
          hz hreadyPair.2 hthin).trans ?_
        exact mul_le_mul_of_nonneg_left hES (mul_nonneg hlen hA)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
      have hident :
          A * E + (ts.length : ℝ) * A * E = ((ts.length : ℝ) + 1) * A * E := by
        ring
      rw [← hident]
      exact add_le_add htermE htailE

/-- The scaled transition tail and the later children decay together on a
thin parent collar. The budget lies strictly above the selected exponent.
Earlier children are not included.
Source: 03-separation.tex:132–147,1080–1104. -/
theorem exists_later_sum_with_tail
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (hp : p.val + 1 < m)
    {a budget : ℝ} (hbudget : a < budget) (later : List ℝ)
    (hlater : ∀ t ∈ later, a < t) :
    ∃ precision : ℝ, 0 < precision ∧
      ∃ far : CoupledFarThreshold G.coupled,
        (∀ u, far.threshold.Ready G.test.path u →
          G.control.far.threshold.Ready G.test.path u) ∧
        ∀ (sign : Bool) (z : ℂ) (K : ℝ) (tail : ℂ),
          0 ≤ K →
          (∀ t ∈ later,
            (sign, PacketLabel.child p (prefixCoefficients ell p) t) ∈
              G.request.labels) →
          z ∈ (G.test.geometry.room sign p).collar →
          far.threshold.Ready G.test.path z.re →
          (1 + G.test.geometry.error.value z.re) * G.test.path.rate p z.re *
              (G.test.geometry.room sign p).collarWidth z.re ≤
            G.test.geometry.epsilon p / (2 * G.test.path.rate p z.re) →
          ‖tail‖ ≤ K * Real.exp
              (-budget * ((G.test.geometry.determination sign p).scale p z).re) →
          ‖Complex.exp ((a : ℂ) * (G.test.geometry.determination sign p).scale p z) *
              tail‖ +
            ((later.map fun t =>
              ‖Complex.exp (((a - t : ℝ) : ℂ) *
                  (G.test.geometry.determination sign p).scale p z) *
                ((G.evaluation ()).raw sign
                  (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z‖).sum) ≤
            (K + (later.length : ℝ) *
                Real.exp (G.coupled.bounds.constant *
                  G.test.path.enteringExceptional ⟨p.val + 1, hp⟩)) *
              Real.exp (-precision * G.test.path.joinCost p z.re) := by
  obtain ⟨precL, hprecL, farL, hbackL, hsum⟩ :=
    exists_later_transition_sum_decay G hp later hlater
  obtain ⟨far, herrBack, herr⟩ :=
    exists_coupled_threshold_error_and_height farL zero_lt_one
  let margin0 := Real.exp (-(1 : ℝ)) * G.test.geometry.epsilon p / 2
  have hmargin0 : 0 < margin0 :=
    div_pos (mul_pos (Real.exp_pos _) (G.test.geometry.epsilon_positive p))
      (by norm_num : (0 : ℝ) < 2)
  have htailRate : 0 < (budget - a) * margin0 :=
    mul_pos (sub_pos.mpr hbudget) hmargin0
  refine ⟨min precL ((budget - a) * margin0), lt_min hprecL htailRate, far, ?_, ?_⟩
  · intro u hready
    exact hbackL u (herrBack () u hready)
  · intro sign z K tail hK hlabels hz hready hthin htail
    have hstart := path_start_lt_of_band_mem G.test.geometry hz.1
    have hcs : G.test.geometry.commonStart < z.re := by
      simpa only [G.test.geometry.common_start] using hz.1.1
    have herr1 : G.test.geometry.error.value z.re ≤ 1 := (herr () z.re hready hcs).1
    set scale := (G.test.geometry.determination sign p).scale p z
    set J := G.test.path.joinCost p z.re
    set actual := Real.exp (-G.test.geometry.error.value z.re) *
      G.test.geometry.epsilon p / 2
    set A := Real.exp (G.coupled.bounds.constant *
      G.test.path.enteringExceptional ⟨p.val + 1, hp⟩)
    set precision := min precL ((budget - a) * margin0)
    set E := Real.exp (-precision * J)
    have hJ : 0 ≤ J := div_nonneg (Real.exp_pos _).le
      ((G.test.geometry.rates_positive sign p z.re hz.1.1).le)
    have hexp1 : Real.exp (-(1 : ℝ)) ≤
        Real.exp (-G.test.geometry.error.value z.re) :=
      Real.exp_le_exp.mpr (by linarith)
    have hactual : margin0 ≤ actual :=
      (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
        (mul_le_mul_of_nonneg_right hexp1 (G.test.geometry.epsilon_positive p).le)
    have hrate : (budget - a) * margin0 ≤ (budget - a) * actual :=
      mul_le_mul_of_nonneg_left hactual (sub_pos.mpr hbudget).le
    have hprecTail : precision ≤ (budget - a) * actual :=
      (min_le_right precL ((budget - a) * margin0)).trans hrate
    have hscaled := thin_collar_scaled_remainder_const G.test.geometry sign p z hz hthin
      budget a K hbudget.le hK tail htail
    have hscaled' : ‖Complex.exp ((a : ℂ) * scale) * tail‖ ≤
        K * Real.exp (-(budget - a) * actual * J) := hscaled
    have hexpTail : -(budget - a) * actual * J ≤ -precision * J := by
      calc -(budget - a) * actual * J
          = -((budget - a) * actual * J) := by ring
        _ ≤ -(precision * J) := neg_le_neg (mul_le_mul_of_nonneg_right hprecTail hJ)
        _ = -precision * J := by ring
    have htailE : ‖Complex.exp ((a : ℂ) * scale) * tail‖ ≤ K * E :=
      hscaled'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexpTail) hK)
    have hsumL := hsum sign z hlabels hz (herrBack () z.re hready) hthin
    have hexpSum : Real.exp (-precL * J) ≤ E := by
      refine Real.exp_le_exp.mpr ?_
      calc -precL * J = -(precL * J) := by ring
        _ ≤ -(precision * J) := neg_le_neg
          (mul_le_mul_of_nonneg_right (min_le_left precL ((budget - a) * margin0)) hJ)
        _ = -precision * J := by ring
    have hsumE :
        ((later.map fun t =>
          ‖Complex.exp (((a - t : ℝ) : ℂ) * scale) *
            ((G.evaluation ()).raw sign
              (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z‖).sum) ≤
          (later.length : ℝ) * A * E := by
      have hsumL' :
          ((later.map fun t =>
            ‖Complex.exp (((a - t : ℝ) : ℂ) * scale) *
              ((G.evaluation ()).raw sign
                (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z‖).sum) ≤
            (later.length : ℝ) * A * Real.exp (-precL * J) := hsumL
      exact hsumL'.trans (mul_le_mul_of_nonneg_left hexpSum
        (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le))
    have hident :
        K * E + (later.length : ℝ) * A * E =
          (K + (later.length : ℝ) * A) * E := by
      ring
    rw [← hident]
    exact add_le_add htailE hsumE

private theorem norm_list_sum_le (xs : List ℂ) :
    ‖xs.sum‖ ≤ (xs.map fun z => ‖z‖).sum := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.sum_cons, List.map_cons, List.sum_cons]
    exact (norm_add_le z zs.sum).trans (add_le_add le_rfl ih)

private theorem filter_ne_cons_drop {a : ℝ} {ts : List ℝ} :
    (a :: ts).filter (· ≠ a) = ts.filter (· ≠ a) := by
  rw [List.filter_cons, decide_eq_false (fun h => h rfl)]
  rfl

private theorem filter_ne_cons_keep {a t : ℝ} {ts : List ℝ} (ht : t ≠ a) :
    (t :: ts).filter (· ≠ a) = t :: ts.filter (· ≠ a) := by
  rw [List.filter_cons, decide_eq_true ht]
  rfl

private theorem filter_gt_cons_drop {a t : ℝ} {ts : List ℝ} (ht : ¬ a < t) :
    (t :: ts).filter (fun s => a < s) = ts.filter (fun s => a < s) := by
  rw [List.filter_cons, decide_eq_false ht]
  rfl

private theorem filter_gt_cons_keep {a t : ℝ} {ts : List ℝ} (ht : a < t) :
    (t :: ts).filter (fun s => a < s) = t :: ts.filter (fun s => a < s) := by
  rw [List.filter_cons, decide_eq_true ht]
  rfl

private theorem filter_lt_cons_drop {a t : ℝ} {ts : List ℝ} (ht : ¬ t < a) :
    (t :: ts).filter (fun s => s < a) = ts.filter (fun s => s < a) := by
  rw [List.filter_cons, decide_eq_false ht]
  rfl

private theorem filter_lt_cons_keep {a t : ℝ} {ts : List ℝ} (ht : t < a) :
    (t :: ts).filter (fun s => s < a) = t :: ts.filter (fun s => s < a) := by
  rw [List.filter_cons, decide_eq_true ht]
  rfl

private theorem filter_ne_sum_eq_gt_add_lt (f : ℝ → ℝ) (a : ℝ) (terms : List ℝ) :
    ((terms.filter (· ≠ a)).map f).sum =
      ((terms.filter (fun t => a < t)).map f).sum +
        ((terms.filter (fun t => t < a)).map f).sum := by
  induction terms with
  | nil => simp
  | cons t ts ih =>
    by_cases ht : t = a
    · subst ht
      rw [filter_ne_cons_drop, filter_gt_cons_drop (lt_irrefl _),
        filter_lt_cons_drop (lt_irrefl _)]
      exact ih
    · rcases lt_or_gt_of_ne ht with hlt | hgt
      · rw [filter_ne_cons_keep ht, filter_gt_cons_drop (not_lt_of_gt hlt),
          filter_lt_cons_keep hlt, List.map_cons, List.sum_cons, List.map_cons,
          List.sum_cons, ih]
        ring
      · rw [filter_ne_cons_keep ht, filter_gt_cons_keep hgt,
          filter_lt_cons_drop (not_lt_of_gt hgt), List.map_cons, List.sum_cons,
          List.map_cons, List.sum_cons, ih]
        ring

/-- On a thin parent collar the empty isolation jet is the scaled transition
tail, the later children, and the earlier children. The tail and the later
children share one precision. The earlier sum is left explicit.
Source: 03-separation.tex:132–147,1080–1104. -/
theorem exists_empty_isolation_later_bound
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (hp : p.val + 1 < m)
    {a budget : ℝ} (hbudget : a < budget) (terms : List ℝ)
    (hnd : terms.Nodup) (ha : a ∈ terms) (sign : Bool)
    (S : FormulaEvaluation (G.evaluation ())
      (childIsolationFormula C sign p ell a) (G.test.admittedRegion G.control.far.threshold sign p .collar))
    (U : FormulaEvaluation (G.evaluation ())
      (PacketFormula.transition sign p (prefixCoefficients ell p) terms)
      (G.test.admittedRegion G.control.far.threshold sign p .collar)) :
    ∃ precision : ℝ, 0 < precision ∧
      ∃ far : CoupledFarThreshold G.coupled,
        (∀ u, far.threshold.Ready G.test.path u →
          G.control.far.threshold.Ready G.test.path u) ∧
        ∀ (z : ℂ) (K : ℝ),
          0 ≤ K →
          (∀ t ∈ terms.filter (fun s => a < s),
            (sign, PacketLabel.child p (prefixCoefficients ell p) t) ∈
              G.request.labels) →
          z ∈ (G.test.geometry.room sign p).collar →
          G.test.InWindow far.threshold z.re →
          (1 + G.test.geometry.error.value z.re) * G.test.path.rate p z.re *
              (G.test.geometry.room sign p).collarWidth z.re ≤
            G.test.geometry.epsilon p / (2 * G.test.path.rate p z.re) →
          ‖U.jet [] z‖ ≤ K * Real.exp
              (-budget * ((G.test.geometry.determination sign p).scale p z).re) →
          ‖S.jet [] z‖ ≤
            (K + ((terms.filter (fun s => a < s)).length : ℝ) *
                Real.exp (G.coupled.bounds.constant *
                  G.test.path.enteringExceptional ⟨p.val + 1, hp⟩)) *
              Real.exp (-precision * G.test.path.joinCost p z.re) +
            ((terms.filter (fun s => s < a)).map fun t =>
              ‖Complex.exp (((a - t : ℝ) : ℂ) *
                  (G.test.geometry.determination sign p).scale p z) *
                ((G.evaluation ()).raw sign
                  (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z‖).sum := by
  have hlater : ∀ t ∈ terms.filter (fun s => a < s), a < t := by
    intro t ht
    exact (decide_eq_true_iff).mp (List.mem_filter.mp ht).2
  obtain ⟨precision, hprec, far, hback, hpack⟩ :=
    exists_later_sum_with_tail G hp hbudget (terms.filter (fun s => a < s)) hlater
  refine ⟨precision, hprec, far, hback, ?_⟩
  intro z K hK hlabels hz hready hthin htail
  have hsplit := childIsolation_jet_sub_transition_scale sign p ell a terms S U ⟨hz, hready.1, hback z.re hready.2⟩ hz hnd ha
  set scale := (G.test.geometry.determination sign p).scale p z
  set term := fun t : ℝ =>
    Complex.exp (((a - t : ℝ) : ℂ) * scale) *
      ((G.evaluation ()).raw sign
        (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z
  have hsumJet : S.jet [] z =
      Complex.exp ((a : ℂ) * scale) * U.jet [] z +
        ((terms.filter (· ≠ a)).map term).sum := by
    have hre : S.jet [] z =
        (S.jet [] z - Complex.exp ((a : ℂ) * scale) * U.jet [] z) +
          Complex.exp ((a : ℂ) * scale) * U.jet [] z := by ring
    rw [hre, hsplit]
    ring
  have hnorm : ‖((terms.filter (· ≠ a)).map term).sum‖ ≤
      ((terms.filter (· ≠ a)).map fun t => ‖term t‖).sum := by
    simpa [List.map_map, Function.comp_def] using
      norm_list_sum_le ((terms.filter (· ≠ a)).map term)
  have hpart := filter_ne_sum_eq_gt_add_lt (fun t => ‖term t‖) a terms
  have hpackz := hpack sign z K (U.jet [] z) hK hlabels hz hready.2 hthin htail
  set head := ‖Complex.exp ((a : ℂ) * scale) * U.jet [] z‖
  set laterSum :=
    ((terms.filter (fun s => a < s)).map fun t => ‖term t‖).sum
  set earlierSum :=
    ((terms.filter (fun s => s < a)).map fun t => ‖term t‖).sum
  set allSum := ((terms.filter (· ≠ a)).map fun t => ‖term t‖).sum
  set bound :=
    (K + ((terms.filter (fun s => a < s)).length : ℝ) *
        Real.exp (G.coupled.bounds.constant *
          G.test.path.enteringExceptional ⟨p.val + 1, hp⟩)) *
      Real.exp (-precision * G.test.path.joinCost p z.re)
  have hnormFold : ‖((terms.filter (· ≠ a)).map term).sum‖ ≤ allSum := hnorm
  have hpartFold : allSum = laterSum + earlierSum := hpart
  have hpackFold : head + laterSum ≤ bound := hpackz
  have hassoc : head + (laterSum + earlierSum) = (head + laterSum) + earlierSum := by
    ring
  calc
    ‖S.jet [] z‖ ≤ head + ‖((terms.filter (· ≠ a)).map term).sum‖ := by
      rw [hsumJet]
      exact norm_add_le _ _
    _ ≤ head + allSum := add_le_add le_rfl hnormFold
    _ = head + (laterSum + earlierSum) := by rw [hpartFold]
    _ = (head + laterSum) + earlierSum := hassoc
    _ ≤ bound + earlierSum := add_le_add hpackFold le_rfl

/-- An earlier child's upgrade absorbs the factor `exp((a - c) Z_p)` by one
quarter of its precision. The bound is the upgrade's own empty jet.
Source: 03-separation.tex:1080–1095. -/
theorem earlier_upgrade_scaled_norm_le
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) {a c : ℝ} (hac : c < a)
    (E : EarlierChildUpgrade G c) (sign : Bool) (z : ℂ)
    (hz : z ∈ (G.test.geometry.room sign p).collar)
    (habs : |a - c| * G.test.geometry.constant * G.test.geometry.epsilon p ≤
      E.precision / 4)
    (hfringe : z ∈ (E.selected.geometry.room sign p).fringe)
    (hheight : (E.selected.geometry.room sign p).good z.re +
        (E.selected.geometry.room sign p).collarWidth z.re < signedHeight sign z)
    (hready : E.far.threshold.Ready G.test.path z.re) :
    ‖Complex.exp (((a - c : ℝ) : ℂ) *
        (G.test.geometry.determination sign p).scale p z) *
      (E.raw sign).jet [] z‖ ≤
      E.constant * Real.exp (-(3 / 4) * E.precision *
        G.test.path.joinCost p z.re) := by
  have hgap : 0 ≤ a - c := (sub_pos.mpr hac).le
  have habsGap :
      (a - c) * G.test.geometry.constant * G.test.geometry.epsilon p ≤
        E.precision / 4 := by
    rw [← abs_of_nonneg hgap]
    exact habs
  exact absorbed_child_product G.test.geometry sign p z hz (a - c) E.precision
    E.constant hgap habsGap ((E.raw sign).jet [] z)
    (E.bound sign z hfringe hheight hready)

private def upgradeConstantSum
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (earlier : List ℝ) (up : ∀ t ∈ earlier, EarlierChildUpgrade G t) : ℝ :=
  match earlier with
  | [] => 0
  | t :: ts =>
    (up t (List.mem_cons_self (a := t) (l := ts))).constant +
      upgradeConstantSum G ts (fun s hs => up s (List.mem_cons_of_mem t hs))

private def upgradePrecision
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (earlier : List ℝ) (up : ∀ t ∈ earlier, EarlierChildUpgrade G t)
    (base : ℝ) : ℝ :=
  match earlier with
  | [] => base
  | t :: ts =>
    min ((3 / 4) * (up t (List.mem_cons_self (a := t) (l := ts))).precision)
      (upgradePrecision G ts (fun s hs => up s (List.mem_cons_of_mem t hs)) base)

private theorem upgradePrecision_pos
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (earlier : List ℝ) (up : ∀ t ∈ earlier, EarlierChildUpgrade G t)
    {base : ℝ} (hbase : 0 < base) :
    0 < upgradePrecision G earlier up base := by
  induction earlier with
  | nil =>
    simpa [upgradePrecision] using hbase
  | cons t ts ih =>
    simp only [upgradePrecision]
    exact lt_min
      (mul_pos (div_pos (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 4))
        (up t (List.mem_cons_self (a := t) (l := ts))).precision_positive)
      (ih (fun s hs => up s (List.mem_cons_of_mem t hs)))

private theorem upgradePrecision_le_base
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (earlier : List ℝ) (up : ∀ t ∈ earlier, EarlierChildUpgrade G t) (base : ℝ) :
    upgradePrecision G earlier up base ≤ base := by
  induction earlier with
  | nil => simp [upgradePrecision]
  | cons t ts ih =>
    simp only [upgradePrecision]
    exact (min_le_right _ _).trans
      (ih (fun s hs => up s (List.mem_cons_of_mem t hs)))

private theorem upgradePrecision_le_child
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (earlier : List ℝ) (up : ∀ t ∈ earlier, EarlierChildUpgrade G t) (base : ℝ)
    {t : ℝ} (ht : t ∈ earlier) :
    upgradePrecision G earlier up base ≤
      (3 / 4) * (up t ht).precision := by
  induction earlier with
  | nil => cases ht
  | cons s ss ih =>
    simp only [upgradePrecision]
    rcases List.mem_cons.mp ht with hhead | htail
    · cases hhead
      have hsame :
          up t ht = up t (List.mem_cons_self (a := t) (l := ss)) :=
        congrArg (up t) (proof_irrel ht (List.mem_cons_self (a := t) (l := ss)))
      rw [hsame]
      exact min_le_left _ _
    · exact (min_le_right _ _).trans
        (ih (fun r hr => up r (List.mem_cons_of_mem s hr)) htail)

private theorem exists_upgrade_far
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (earlier : List ℝ) (up : ∀ t ∈ earlier, EarlierChildUpgrade G t)
    (far0 : CoupledFarThreshold G.coupled) :
    ∃ far : CoupledFarThreshold G.coupled,
      (∀ u, far.threshold.Ready G.test.path u →
        far0.threshold.Ready G.test.path u) ∧
      (∀ t (ht : t ∈ earlier) u, far.threshold.Ready G.test.path u →
        (up t ht).far.threshold.Ready G.test.path u) := by
  induction earlier with
  | nil =>
    refine ⟨far0, fun _ h => h, ?_⟩
    intro t ht _ _
    cases ht
  | cons t ts ih =>
    obtain ⟨farTail, h0, htail⟩ :=
      ih (fun s hs => up s (List.mem_cons_of_mem t hs))
    refine ⟨combineCoupledFarThreshold farTail
      ((up t (List.mem_cons_self (a := t) (l := ts))).far), ?_, ?_⟩
    · intro u hready
      exact h0 u (combineCoupledFarThreshold_ready (i := ()) hready).1
    · intro s hs u hready
      have hpair := combineCoupledFarThreshold_ready (i := ()) hready
      rcases List.mem_cons.mp hs with hhead | hmem
      · cases hhead
        have hsame :
            up t hs = up t (List.mem_cons_self (a := t) (l := ts)) :=
          congrArg (up t) (proof_irrel hs (List.mem_cons_self (a := t) (l := ts)))
        have hreadyHead :
            (up t (List.mem_cons_self (a := t) (l := ts))).far.threshold.Ready
              G.test.path u := hpair.2
        simpa [hsame] using hreadyHead
      · exact htail s hmem u hpair.1

private theorem earlier_jet_sum_le
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    {a : ℝ} (earlier : List ℝ) (hlt : ∀ t ∈ earlier, t < a)
    (up : ∀ t ∈ earlier, EarlierChildUpgrade G t)
    (habs : ∀ t (ht : t ∈ earlier),
      |a - t| * G.test.geometry.constant * G.test.geometry.epsilon p ≤
        (up t ht).precision / 4)
    (sign : Bool) (z : ℂ) (hz : z ∈ (G.test.geometry.room sign p).collar)
    (hready : ∀ t (ht : t ∈ earlier),
      (up t ht).far.threshold.Ready G.test.path z.re)
    (hpoint : ∀ t (ht : t ∈ earlier),
      z ∈ ((up t ht).selected.geometry.room sign p).fringe ∧
        ((up t ht).selected.geometry.room sign p).good z.re +
          ((up t ht).selected.geometry.room sign p).collarWidth z.re <
            signedHeight sign z ∧
        ((G.evaluation ()).raw sign
          (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z =
          ((up t ht).raw sign).jet [] z)
    (q : ℝ) (hq : ∀ t (ht : t ∈ earlier), q ≤ (3 / 4) * (up t ht).precision)
    (hJ : 0 ≤ G.test.path.joinCost p z.re) :
    ((earlier.map fun t =>
      ‖Complex.exp (((a - t : ℝ) : ℂ) *
          (G.test.geometry.determination sign p).scale p z) *
        ((G.evaluation ()).raw sign
          (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z‖).sum) ≤
      upgradeConstantSum G earlier up *
        Real.exp (-q * G.test.path.joinCost p z.re) := by
  induction earlier with
  | nil => simp [upgradeConstantSum]
  | cons t ts ih =>
    let ht0 : t ∈ t :: ts := List.mem_cons_self (a := t) (l := ts)
    let E := up t ht0
    have hlt0 : t < a := hlt t ht0
    have hpt := hpoint t ht0
    have hup := earlier_upgrade_scaled_norm_le G hlt0 E sign z hz (habs t ht0)
      hpt.1 hpt.2.1 (hready t ht0)
    set J := G.test.path.joinCost p z.re
    set scale := (G.test.geometry.determination sign p).scale p z
    have hJq : -(3 / 4) * E.precision * J ≤ -q * J := by
      calc -(3 / 4) * E.precision * J
          = -((3 / 4) * E.precision * J) := by ring
        _ ≤ -(q * J) := neg_le_neg
          (mul_le_mul_of_nonneg_right (hq t ht0) hJ)
        _ = -q * J := by ring
    have hhead :
        ‖Complex.exp (((a - t : ℝ) : ℂ) * scale) *
          ((G.evaluation ()).raw sign
            (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z‖ ≤
          E.constant * Real.exp (-q * J) := by
      have hraw :
          ‖Complex.exp (((a - t : ℝ) : ℂ) * scale) * (E.raw sign).jet [] z‖ ≤
            E.constant * Real.exp (-(3 / 4) * E.precision * J) := by
        simpa [scale, J] using hup
      have hjet :
          ‖Complex.exp (((a - t : ℝ) : ℂ) * scale) *
            ((G.evaluation ()).raw sign
              (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z‖ =
            ‖Complex.exp (((a - t : ℝ) : ℂ) * scale) * (E.raw sign).jet [] z‖ := by
        rw [hpt.2.2]
      rw [hjet]
      refine hraw.trans ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hJq) E.constant_positive.le
    have htail :=
      ih (fun s hs => hlt s (List.mem_cons_of_mem t hs))
        (fun s hs => up s (List.mem_cons_of_mem t hs))
        (fun s hs => habs s (List.mem_cons_of_mem t hs))
        (fun s hs => hready s (List.mem_cons_of_mem t hs))
        (fun s hs => hpoint s (List.mem_cons_of_mem t hs))
        (fun s hs => hq s (List.mem_cons_of_mem t hs))
    simp only [List.map_cons, List.sum_cons, upgradeConstantSum]
    calc ‖Complex.exp (((a - t : ℝ) : ℂ) * scale) *
          ((G.evaluation ()).raw sign
            (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z‖ +
          ((ts.map fun s =>
            ‖Complex.exp (((a - s : ℝ) : ℂ) * scale) *
              ((G.evaluation ()).raw sign
                (PacketLabel.child p (prefixCoefficients ell p) s)).jet [] z‖).sum)
        ≤ E.constant * Real.exp (-q * J) +
            upgradeConstantSum G ts (fun s hs => up s (List.mem_cons_of_mem t hs)) *
              Real.exp (-q * J) := add_le_add hhead htail
      _ = (E.constant +
            upgradeConstantSum G ts (fun s hs => up s (List.mem_cons_of_mem t hs))) *
            Real.exp (-q * J) := by ring

/-- The tail, the later children, and the earlier upgrades share one precision.
Each earlier jet comparison stays a hypothesis.
Source: 03-separation.tex:1080–1104. -/
theorem exists_empty_isolation_absorbed_bound
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (hp : p.val + 1 < m)
    {a budget : ℝ} (hbudget : a < budget) (terms : List ℝ)
    (hnd : terms.Nodup) (ha : a ∈ terms) (sign : Bool)
    (S : FormulaEvaluation (G.evaluation ())
      (childIsolationFormula C sign p ell a) (G.test.admittedRegion G.control.far.threshold sign p .collar))
    (U : FormulaEvaluation (G.evaluation ())
      (PacketFormula.transition sign p (prefixCoefficients ell p) terms)
      (G.test.admittedRegion G.control.far.threshold sign p .collar))
    (up : ∀ t ∈ terms.filter (fun s => s < a), EarlierChildUpgrade G t)
    (habs : ∀ t (ht : t ∈ terms.filter (fun s => s < a)),
      |a - t| * G.test.geometry.constant * G.test.geometry.epsilon p ≤
        (up t ht).precision / 4) :
    ∃ precision : ℝ, 0 < precision ∧
      ∃ far : CoupledFarThreshold G.coupled,
        (∀ u, far.threshold.Ready G.test.path u →
          G.control.far.threshold.Ready G.test.path u) ∧
        (∀ t (ht : t ∈ terms.filter (fun s => s < a)) u,
          far.threshold.Ready G.test.path u →
            (up t ht).far.threshold.Ready G.test.path u) ∧
        ∀ (z : ℂ) (K : ℝ),
          0 ≤ K →
          (∀ t ∈ terms.filter (fun s => a < s),
            (sign, PacketLabel.child p (prefixCoefficients ell p) t) ∈
              G.request.labels) →
          z ∈ (G.test.geometry.room sign p).collar →
          G.test.InWindow far.threshold z.re →
          (1 + G.test.geometry.error.value z.re) * G.test.path.rate p z.re *
              (G.test.geometry.room sign p).collarWidth z.re ≤
            G.test.geometry.epsilon p / (2 * G.test.path.rate p z.re) →
          ‖U.jet [] z‖ ≤ K * Real.exp
              (-budget * ((G.test.geometry.determination sign p).scale p z).re) →
          (∀ t (ht : t ∈ terms.filter (fun s => s < a)),
            z ∈ ((up t ht).selected.geometry.room sign p).fringe ∧
              ((up t ht).selected.geometry.room sign p).good z.re +
                ((up t ht).selected.geometry.room sign p).collarWidth z.re <
                  signedHeight sign z ∧
              ((G.evaluation ()).raw sign
                (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z =
                ((up t ht).raw sign).jet [] z) →
          ‖S.jet [] z‖ ≤
            (K + ((terms.filter (fun s => a < s)).length : ℝ) *
                Real.exp (G.coupled.bounds.constant *
                  G.test.path.enteringExceptional ⟨p.val + 1, hp⟩) +
              upgradeConstantSum G (terms.filter (fun s => s < a)) up) *
              Real.exp (-precision * G.test.path.joinCost p z.re) := by
  obtain ⟨precL, hprecL, farL, hbackL, hpack⟩ :=
    exists_empty_isolation_later_bound G hp hbudget terms hnd ha sign S U
  let earlier := terms.filter (fun s => s < a)
  have hprec : 0 < upgradePrecision G earlier up precL :=
    upgradePrecision_pos G earlier up hprecL
  obtain ⟨far, hfarL, hfarUp⟩ := exists_upgrade_far G earlier up farL
  refine ⟨upgradePrecision G earlier up precL, hprec, far, ?_, ?_, ?_⟩
  · intro u hready
    exact hbackL u (hfarL u hready)
  · intro t ht u hready
    exact hfarUp t ht u hready
  · intro z K hK hlabels hz hready hthin htail hpoint
    have hpackz := hpack z K hK hlabels hz ⟨hready.1, hfarL z.re hready.2⟩ hthin htail
    have hJ : 0 ≤ G.test.path.joinCost p z.re :=
      div_nonneg (Real.exp_pos _).le
        ((G.test.geometry.rates_positive sign p z.re hz.1.1).le)
    set q := upgradePrecision G earlier up precL
    set J := G.test.path.joinCost p z.re
    set A := K + ((terms.filter (fun s => a < s)).length : ℝ) *
      Real.exp (G.coupled.bounds.constant *
        G.test.path.enteringExceptional ⟨p.val + 1, hp⟩)
    set B := upgradeConstantSum G earlier up
    set earlierSum :=
      ((earlier.map fun t =>
        ‖Complex.exp (((a - t : ℝ) : ℂ) *
            (G.test.geometry.determination sign p).scale p z) *
          ((G.evaluation ()).raw sign
            (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z‖).sum)
    have hqBase : q ≤ precL := upgradePrecision_le_base G earlier up precL
    have hJexp : -precL * J ≤ -q * J := by
      calc -precL * J = -(precL * J) := by ring
        _ ≤ -(q * J) := neg_le_neg (mul_le_mul_of_nonneg_right hqBase hJ)
        _ = -q * J := by ring
    have hA : 0 ≤ A :=
      add_nonneg hK (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    have hlaterA : A * Real.exp (-precL * J) ≤ A * Real.exp (-q * J) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hJexp) hA
    have hlt : ∀ t ∈ earlier, t < a := by
      intro t ht
      exact (decide_eq_true_iff).mp (List.mem_filter.mp ht).2
    have hsumE : earlierSum ≤ B * Real.exp (-q * J) := by
      simpa [earlierSum, B, q, J] using
        earlier_jet_sum_le G earlier hlt up habs sign z hz
          (fun t ht => hfarUp t ht z.re hready.2) hpoint q
          (fun t ht => upgradePrecision_le_child G earlier up precL ht) hJ
    have hpackFold : ‖S.jet [] z‖ ≤ A * Real.exp (-precL * J) + earlierSum := hpackz
    have hident :
        A * Real.exp (-q * J) + B * Real.exp (-q * J) =
          (A + B) * Real.exp (-q * J) := by ring
    calc ‖S.jet [] z‖ ≤ A * Real.exp (-precL * J) + earlierSum := hpackFold
      _ ≤ A * Real.exp (-q * J) + earlierSum := add_le_add hlaterA le_rfl
      _ ≤ A * Real.exp (-q * J) + B * Real.exp (-q * J) := add_le_add le_rfl hsumE
      _ = (A + B) * Real.exp (-q * J) := hident

/-- A parent-collar point of a requested earlier child lies in that child's
evaluation domain. The request label is still a hypothesis: the selected
control only forces labels through level `p`.
Source: 03-separation.tex:106–109,1080–1092. -/
theorem earlier_child_collar_in_evaluation
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (hp : p.val + 1 < m)
    (sign : Bool) (c : ℝ) (z : ℂ)
    (hz : z ∈ (G.test.geometry.room sign p).collar)
    (hw : G.test.InWindow G.control.far.threshold z.re)
    (hlabel : (sign, PacketLabel.child p (prefixCoefficients ell p) c) ∈
      G.request.labels) :
    z ∈ (G.evaluation ()).domain sign
      (PacketLabel.child p (prefixCoefficients ell p) c) :=
  (G.coupled.bounds.coverage () z ⟨hw.1, G.control.far.packet_ready () z.re hw.2⟩).1 sign _
    (Or.inl ⟨⟨p.val + 1, hp⟩, Fin.snoc (prefixCoefficients ell p) c, rfl, hlabel,
      (collar_inward_next G.test.geometry hp hz).1, (collar_inward_next G.test.geometry hp hz).2.2.le⟩)

/-- An earlier upgrade and the current evaluation agree on the empty jet
once the collar point lies in the upgrade fringe, above that child's good
contour, and in the evaluation domain. The upgrade cover supplies its own
domain, and the common retained tag identifies the two values.
Source: 03-separation.tex:1080–1092. -/
theorem earlier_upgrade_evaluation_jet_eq
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) {c : ℝ}
    (E : EarlierChildUpgrade G c) (sign : Bool) (z : ℂ)
    (hfringe : z ∈ (E.selected.geometry.room sign p).fringe)
    (hheight : (E.selected.geometry.room sign p).good z.re +
        (E.selected.geometry.room sign p).collarWidth z.re < signedHeight sign z)
    (hready : E.far.threshold.Ready G.test.path z.re)
    (hdom : z ∈ (G.evaluation ()).domain sign
      (PacketLabel.child p (prefixCoefficients ell p) c)) :
    ((G.evaluation ()).raw sign
        (PacketLabel.child p (prefixCoefficients ell p) c)).jet [] z =
      (E.raw sign).jet [] z :=
  liftedEvaluation_empty_jet_eq
    ((G.evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) c))
    (E.raw sign) ((E.lift sign).symm) hdom
    (E.covers_fringe sign z hfringe hheight hready)

/-- The absorbed quarter bound applies to the evaluation's empty jet, once
that jet has been identified with the upgrade.
Source: 03-separation.tex:1080–1095. -/
theorem earlier_upgrade_evaluation_scaled_norm_le
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) {a c : ℝ} (hac : c < a)
    (E : EarlierChildUpgrade G c) (sign : Bool) (z : ℂ)
    (hz : z ∈ (G.test.geometry.room sign p).collar)
    (habs : |a - c| * G.test.geometry.constant * G.test.geometry.epsilon p ≤
      E.precision / 4)
    (hfringe : z ∈ (E.selected.geometry.room sign p).fringe)
    (hheight : (E.selected.geometry.room sign p).good z.re +
        (E.selected.geometry.room sign p).collarWidth z.re < signedHeight sign z)
    (hready : E.far.threshold.Ready G.test.path z.re)
    (hdom : z ∈ (G.evaluation ()).domain sign
      (PacketLabel.child p (prefixCoefficients ell p) c)) :
    ‖Complex.exp (((a - c : ℝ) : ℂ) *
        (G.test.geometry.determination sign p).scale p z) *
      ((G.evaluation ()).raw sign
        (PacketLabel.child p (prefixCoefficients ell p) c)).jet [] z‖ ≤
      E.constant * Real.exp (-(3 / 4) * E.precision *
        G.test.path.joinCost p z.re) := by
  rw [earlier_upgrade_evaluation_jet_eq G E sign z hfringe hheight hready hdom]
  exact earlier_upgrade_scaled_norm_le G hac E sign z hz habs hfringe hheight
    hready

/-- The tail, the later children, and the earlier upgrades share one
precision. Each earlier empty jet is the evaluation jet on the upgrade
fringe, so the comparison is no longer a separate hypothesis.
Source: 03-separation.tex:1080–1104. -/
theorem exists_empty_isolation_identified_bound
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (hp : p.val + 1 < m)
    {a budget : ℝ} (hbudget : a < budget) (terms : List ℝ)
    (hnd : terms.Nodup) (ha : a ∈ terms) (sign : Bool)
    (S : FormulaEvaluation (G.evaluation ())
      (childIsolationFormula C sign p ell a) (G.test.admittedRegion G.control.far.threshold sign p .collar))
    (U : FormulaEvaluation (G.evaluation ())
      (PacketFormula.transition sign p (prefixCoefficients ell p) terms)
      (G.test.admittedRegion G.control.far.threshold sign p .collar))
    (up : ∀ t ∈ terms.filter (fun s => s < a), EarlierChildUpgrade G t)
    (habs : ∀ t (ht : t ∈ terms.filter (fun s => s < a)),
      |a - t| * G.test.geometry.constant * G.test.geometry.epsilon p ≤
        (up t ht).precision / 4) :
    ∃ precision : ℝ, 0 < precision ∧
      ∃ far : CoupledFarThreshold G.coupled,
        (∀ u, far.threshold.Ready G.test.path u →
          G.control.far.threshold.Ready G.test.path u) ∧
        (∀ t (ht : t ∈ terms.filter (fun s => s < a)) u,
          far.threshold.Ready G.test.path u →
            (up t ht).far.threshold.Ready G.test.path u) ∧
        ∀ (z : ℂ) (K : ℝ),
          0 ≤ K →
          (∀ t ∈ terms.filter (fun s => a < s),
            (sign, PacketLabel.child p (prefixCoefficients ell p) t) ∈
              G.request.labels) →
          z ∈ (G.test.geometry.room sign p).collar →
          G.test.InWindow far.threshold z.re →
          (1 + G.test.geometry.error.value z.re) * G.test.path.rate p z.re *
              (G.test.geometry.room sign p).collarWidth z.re ≤
            G.test.geometry.epsilon p / (2 * G.test.path.rate p z.re) →
          ‖U.jet [] z‖ ≤ K * Real.exp
              (-budget * ((G.test.geometry.determination sign p).scale p z).re) →
          (∀ t (ht : t ∈ terms.filter (fun s => s < a)),
            z ∈ ((up t ht).selected.geometry.room sign p).fringe ∧
              ((up t ht).selected.geometry.room sign p).good z.re +
                ((up t ht).selected.geometry.room sign p).collarWidth z.re <
                  signedHeight sign z ∧
              z ∈ (G.evaluation ()).domain sign
                (PacketLabel.child p (prefixCoefficients ell p) t)) →
          ‖S.jet [] z‖ ≤
            (K + ((terms.filter (fun s => a < s)).length : ℝ) *
                Real.exp (G.coupled.bounds.constant *
                  G.test.path.enteringExceptional ⟨p.val + 1, hp⟩) +
              upgradeConstantSum G (terms.filter (fun s => s < a)) up) *
              Real.exp (-precision * G.test.path.joinCost p z.re) := by
  obtain ⟨precision, hprec, far, hcontrol, hups, hpack⟩ :=
    exists_empty_isolation_absorbed_bound G hp hbudget terms hnd ha sign S U up habs
  refine ⟨precision, hprec, far, hcontrol, hups, ?_⟩
  intro z K hK hlabels hz hready hthin htail hpoint
  apply hpack z K hK hlabels hz hready hthin htail
  intro t ht
  have hpt := hpoint t ht
  exact ⟨hpt.1, hpt.2.1,
    earlier_upgrade_evaluation_jet_eq G (up t ht) sign z hpt.1 hpt.2.1
      (hups t ht z.re hready.2) hpt.2.2⟩

/-- A requested earlier child on the parent collar has the upgrade's empty
jet. The request label puts the collar point in the evaluation domain.
Source: 03-separation.tex:106–109,1080–1092. -/
theorem earlier_upgrade_labeled_jet_eq
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (hp : p.val + 1 < m) {c : ℝ}
    (E : EarlierChildUpgrade G c) (sign : Bool) (z : ℂ)
    (hz : z ∈ (G.test.geometry.room sign p).collar)
    (hfringe : z ∈ (E.selected.geometry.room sign p).fringe)
    (hheight : (E.selected.geometry.room sign p).good z.re +
        (E.selected.geometry.room sign p).collarWidth z.re < signedHeight sign z)
    (hready : E.far.threshold.Ready G.test.path z.re)
    (hw : G.test.InWindow G.control.far.threshold z.re)
    (hlabel : (sign, PacketLabel.child p (prefixCoefficients ell p) c) ∈
      G.request.labels) :
    ((G.evaluation ()).raw sign
        (PacketLabel.child p (prefixCoefficients ell p) c)).jet [] z =
      (E.raw sign).jet [] z :=
  earlier_upgrade_evaluation_jet_eq G E sign z hfringe hheight hready
    (earlier_child_collar_in_evaluation G hp sign c z hz hw hlabel)

/-- The tail, the later children, and the earlier upgrades share one
precision. Each earlier request label identifies the evaluation jet, so
domain membership is no longer a separate hypothesis.
Source: 03-separation.tex:1080–1104. -/
theorem exists_empty_isolation_labeled_bound
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (hp : p.val + 1 < m)
    {a budget : ℝ} (hbudget : a < budget) (terms : List ℝ)
    (hnd : terms.Nodup) (ha : a ∈ terms) (sign : Bool)
    (S : FormulaEvaluation (G.evaluation ())
      (childIsolationFormula C sign p ell a) (G.test.admittedRegion G.control.far.threshold sign p .collar))
    (U : FormulaEvaluation (G.evaluation ())
      (PacketFormula.transition sign p (prefixCoefficients ell p) terms)
      (G.test.admittedRegion G.control.far.threshold sign p .collar))
    (up : ∀ t ∈ terms.filter (fun s => s < a), EarlierChildUpgrade G t)
    (habs : ∀ t (ht : t ∈ terms.filter (fun s => s < a)),
      |a - t| * G.test.geometry.constant * G.test.geometry.epsilon p ≤
        (up t ht).precision / 4) :
    ∃ precision : ℝ, 0 < precision ∧
      ∃ far : CoupledFarThreshold G.coupled,
        (∀ u, far.threshold.Ready G.test.path u →
          G.control.far.threshold.Ready G.test.path u) ∧
        (∀ t (ht : t ∈ terms.filter (fun s => s < a)) u,
          far.threshold.Ready G.test.path u →
            (up t ht).far.threshold.Ready G.test.path u) ∧
        ∀ (z : ℂ) (K : ℝ),
          0 ≤ K →
          (∀ t ∈ terms.filter (fun s => a < s),
            (sign, PacketLabel.child p (prefixCoefficients ell p) t) ∈
              G.request.labels) →
          z ∈ (G.test.geometry.room sign p).collar →
          G.test.InWindow far.threshold z.re →
          (1 + G.test.geometry.error.value z.re) * G.test.path.rate p z.re *
              (G.test.geometry.room sign p).collarWidth z.re ≤
            G.test.geometry.epsilon p / (2 * G.test.path.rate p z.re) →
          ‖U.jet [] z‖ ≤ K * Real.exp
              (-budget * ((G.test.geometry.determination sign p).scale p z).re) →
          (∀ t (ht : t ∈ terms.filter (fun s => s < a)),
            z ∈ ((up t ht).selected.geometry.room sign p).fringe ∧
              ((up t ht).selected.geometry.room sign p).good z.re +
                ((up t ht).selected.geometry.room sign p).collarWidth z.re <
                  signedHeight sign z ∧
              (sign, PacketLabel.child p (prefixCoefficients ell p) t) ∈
                G.request.labels) →
          ‖S.jet [] z‖ ≤
            (K + ((terms.filter (fun s => a < s)).length : ℝ) *
                Real.exp (G.coupled.bounds.constant *
                  G.test.path.enteringExceptional ⟨p.val + 1, hp⟩) +
              upgradeConstantSum G (terms.filter (fun s => s < a)) up) *
              Real.exp (-precision * G.test.path.joinCost p z.re) := by
  obtain ⟨precision, hprec, far, hcontrol, hups, hpack⟩ :=
    exists_empty_isolation_identified_bound G hp hbudget terms hnd ha sign S U up habs
  refine ⟨precision, hprec, far, hcontrol, hups, ?_⟩
  intro z K hK hlabels hz hready hthin htail hpoint
  apply hpack z K hK hlabels hz hready hthin htail
  intro t ht
  have hpt := hpoint t ht
  exact ⟨hpt.1, hpt.2.1,
    earlier_child_collar_in_evaluation G hp sign t z hz
      ⟨hready.1, hcontrol z.re hready.2⟩ hpt.2.2⟩

/-- A level-`p` uniform transition supplies the tail of the empty isolation
bound once its readiness follows from the coupled control.
Source: 03-separation.tex:132–147,1080–1104. -/
theorem exists_empty_isolation_transition_bound
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (hp : p.val + 1 < m)
    {a budget : ℝ} (hbudget : a < budget) (sign : Bool)
    (S : FormulaEvaluation (G.evaluation ())
      (childIsolationFormula C sign p ell a)
      (G.test.admittedRegion G.control.far.threshold sign p .collar))
    {H : RateThreshold m} {K : ℝ} (hK : 0 ≤ K)
    (Tr : UniformTransition G.family G.evaluation
      (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) H K)
    (ha : a ∈ Tr.truncation.terms)
    (hH : ∀ u, G.control.far.threshold.Ready G.test.path u →
      H.Ready G.test.path u)
    (up : ∀ t ∈ Tr.truncation.terms.toList.filter (fun s => s < a),
      EarlierChildUpgrade G t)
    (habs : ∀ t (ht : t ∈ Tr.truncation.terms.toList.filter (fun s => s < a)),
      |a - t| * G.test.geometry.constant * G.test.geometry.epsilon p ≤
        (up t ht).precision / 4) :
    ∃ precision : ℝ, 0 < precision ∧
      ∃ far : CoupledFarThreshold G.coupled,
        (∀ u, far.threshold.Ready G.test.path u →
          G.control.far.threshold.Ready G.test.path u) ∧
        (∀ t (ht : t ∈ Tr.truncation.terms.toList.filter (fun s => s < a)) u,
          far.threshold.Ready G.test.path u →
            (up t ht).far.threshold.Ready G.test.path u) ∧
        ∀ (z : ℂ),
          (∀ t ∈ Tr.truncation.terms.toList.filter (fun s => a < s),
            (sign, PacketLabel.child p (prefixCoefficients ell p) t) ∈
              G.request.labels) →
          z ∈ (G.test.geometry.room sign p).collar →
          G.test.InWindow far.threshold z.re →
          (1 + G.test.geometry.error.value z.re) * G.test.path.rate p z.re *
              (G.test.geometry.room sign p).collarWidth z.re ≤
            G.test.geometry.epsilon p / (2 * G.test.path.rate p z.re) →
          (∀ t (ht : t ∈ Tr.truncation.terms.toList.filter (fun s => s < a)),
            z ∈ ((up t ht).selected.geometry.room sign p).fringe ∧
              ((up t ht).selected.geometry.room sign p).good z.re +
                ((up t ht).selected.geometry.room sign p).collarWidth z.re <
                  signedHeight sign z ∧
              (sign, PacketLabel.child p (prefixCoefficients ell p) t) ∈
                G.request.labels) →
          ‖S.jet [] z‖ ≤
            (K + ((Tr.truncation.terms.toList.filter (fun s => a < s)).length : ℝ) *
                Real.exp (G.coupled.bounds.constant *
                  G.test.path.enteringExceptional ⟨p.val + 1, hp⟩) +
              upgradeConstantSum G
                (Tr.truncation.terms.toList.filter (fun s => s < a)) up) *
              Real.exp (-precision * G.test.path.joinCost p z.re) := by
  obtain ⟨precision, hprec, far, hcontrol, hups, hpack⟩ :=
    exists_empty_isolation_labeled_bound G hp hbudget Tr.truncation.terms.toList
      (Finset.nodup_toList _) (Finset.mem_toList.mpr ha) sign S
      (formulaEvaluation_subset (Tr.evaluation ()) (fun z hz =>
        ⟨BandRoom.collar_subset_fringe (G.test.geometry.room sign p) hz.1, hz.2.1, hH z.re hz.2.2⟩))
      up habs
  refine ⟨precision, hprec, far, hcontrol, hups, ?_⟩
  intro z hlabels hz hready hthin hpoint
  have hHready : H.Ready G.test.path z.re := hH z.re (hcontrol z.re hready.2)
  have htail := uniformTransition_collar_jet Tr () G.control.zeroth hz ⟨hready.1, hHready⟩
  exact hpack z K hK hlabels hz hready hthin htail hpoint

/-- A requested selected-child label puts the isolation formula on the
parent collar. The level-`p` logarithm and the selected prefix are already
requested by the coupled control.
Source: 03-separation.tex:106–109,132–147. -/
noncomputable def childIsolation_selected_collar_evaluation
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (hp : p.val + 1 < m)
    (sign : Bool) (a : ℝ)
    (hchild : (sign, PacketLabel.child p (prefixCoefficients ell p) a) ∈
      G.request.labels) :
    FormulaEvaluation (G.evaluation ())
      (childIsolationFormula C sign p ell a)
      (G.test.admittedRegion G.control.far.threshold sign p .collar) :=
  childIsolationFormulaEvaluation (G.evaluation ()) sign p ell a
    (fun _ hz => hz.1.1)
    (fun z hz =>
      (G.coupled.bounds.coverage () z ⟨hz.2.1, G.control.far.packet_ready () z.re hz.2.2⟩).1 sign _
        (Or.inl ⟨p, _, rfl, G.control.raw_labels sign p le_rfl,
          BandRoom.fringe_subset_belowSide _ (BandRoom.collar_subset_fringe _ hz.1)⟩))
    (fun z hz => earlier_child_collar_in_evaluation G hp sign a z hz.1 hz.2 hchild)

/-- The empty isolation bound on the parent collar, with the formula
evaluation supplied by a requested selected-child label.
Source: 03-separation.tex:132–147,1080–1104. -/
theorem exists_empty_isolation_requested_bound
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (hp : p.val + 1 < m)
    {a budget : ℝ} (hbudget : a < budget) (sign : Bool)
    (hchild : (sign, PacketLabel.child p (prefixCoefficients ell p) a) ∈
      G.request.labels)
    {H : RateThreshold m} {K : ℝ} (hK : 0 ≤ K)
    (Tr : UniformTransition G.family G.evaluation
      (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) H K)
    (ha : a ∈ Tr.truncation.terms)
    (hH : ∀ u, G.control.far.threshold.Ready G.test.path u →
      H.Ready G.test.path u)
    (up : ∀ t ∈ Tr.truncation.terms.toList.filter (fun s => s < a),
      EarlierChildUpgrade G t)
    (habs : ∀ t (ht : t ∈ Tr.truncation.terms.toList.filter (fun s => s < a)),
      |a - t| * G.test.geometry.constant * G.test.geometry.epsilon p ≤
        (up t ht).precision / 4) :
    ∃ precision : ℝ, 0 < precision ∧
      ∃ far : CoupledFarThreshold G.coupled,
        (∀ u, far.threshold.Ready G.test.path u →
          G.control.far.threshold.Ready G.test.path u) ∧
        (∀ t (ht : t ∈ Tr.truncation.terms.toList.filter (fun s => s < a)) u,
          far.threshold.Ready G.test.path u →
            (up t ht).far.threshold.Ready G.test.path u) ∧
        ∀ (z : ℂ),
          (∀ t ∈ Tr.truncation.terms.toList.filter (fun s => a < s),
            (sign, PacketLabel.child p (prefixCoefficients ell p) t) ∈
              G.request.labels) →
          z ∈ (G.test.geometry.room sign p).collar →
          G.test.InWindow far.threshold z.re →
          (1 + G.test.geometry.error.value z.re) * G.test.path.rate p z.re *
              (G.test.geometry.room sign p).collarWidth z.re ≤
            G.test.geometry.epsilon p / (2 * G.test.path.rate p z.re) →
          (∀ t (ht : t ∈ Tr.truncation.terms.toList.filter (fun s => s < a)),
            z ∈ ((up t ht).selected.geometry.room sign p).fringe ∧
              ((up t ht).selected.geometry.room sign p).good z.re +
                ((up t ht).selected.geometry.room sign p).collarWidth z.re <
                  signedHeight sign z ∧
              (sign, PacketLabel.child p (prefixCoefficients ell p) t) ∈
                G.request.labels) →
          ‖(childIsolation_selected_collar_evaluation G hp sign a hchild).jet [] z‖ ≤
            (K + ((Tr.truncation.terms.toList.filter (fun s => a < s)).length : ℝ) *
                Real.exp (G.coupled.bounds.constant *
                  G.test.path.enteringExceptional ⟨p.val + 1, hp⟩) +
              upgradeConstantSum G
                (Tr.truncation.terms.toList.filter (fun s => s < a)) up) *
              Real.exp (-precision * G.test.path.joinCost p z.re) := by
  exact exists_empty_isolation_transition_bound G hp hbudget sign
    (childIsolation_selected_collar_evaluation G hp sign a hchild)
    hK Tr ha hH up habs

/-- The same parent-collar bound, written as the scaled prefix minus the
selected child.
Source: 03-separation.tex:132–147,1080–1104. -/
theorem exists_empty_isolation_requested_scalar_bound
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (hp : p.val + 1 < m)
    {a budget : ℝ} (hbudget : a < budget) (sign : Bool)
    (hchild : (sign, PacketLabel.child p (prefixCoefficients ell p) a) ∈
      G.request.labels)
    {H : RateThreshold m} {K : ℝ} (hK : 0 ≤ K)
    (Tr : UniformTransition G.family G.evaluation
      (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) H K)
    (ha : a ∈ Tr.truncation.terms)
    (hH : ∀ u, G.control.far.threshold.Ready G.test.path u →
      H.Ready G.test.path u)
    (up : ∀ t ∈ Tr.truncation.terms.toList.filter (fun s => s < a),
      EarlierChildUpgrade G t)
    (habs : ∀ t (ht : t ∈ Tr.truncation.terms.toList.filter (fun s => s < a)),
      |a - t| * G.test.geometry.constant * G.test.geometry.epsilon p ≤
        (up t ht).precision / 4) :
    ∃ precision : ℝ, 0 < precision ∧
      ∃ far : CoupledFarThreshold G.coupled,
        (∀ u, far.threshold.Ready G.test.path u →
          G.control.far.threshold.Ready G.test.path u) ∧
        (∀ t (ht : t ∈ Tr.truncation.terms.toList.filter (fun s => s < a)) u,
          far.threshold.Ready G.test.path u →
            (up t ht).far.threshold.Ready G.test.path u) ∧
        ∀ (z : ℂ),
          (∀ t ∈ Tr.truncation.terms.toList.filter (fun s => a < s),
            (sign, PacketLabel.child p (prefixCoefficients ell p) t) ∈
              G.request.labels) →
          z ∈ (G.test.geometry.room sign p).collar →
          G.test.InWindow far.threshold z.re →
          (1 + G.test.geometry.error.value z.re) * G.test.path.rate p z.re *
              (G.test.geometry.room sign p).collarWidth z.re ≤
            G.test.geometry.epsilon p / (2 * G.test.path.rate p z.re) →
          (∀ t (ht : t ∈ Tr.truncation.terms.toList.filter (fun s => s < a)),
            z ∈ ((up t ht).selected.geometry.room sign p).fringe ∧
              ((up t ht).selected.geometry.room sign p).good z.re +
                ((up t ht).selected.geometry.room sign p).collarWidth z.re <
                  signedHeight sign z ∧
              (sign, PacketLabel.child p (prefixCoefficients ell p) t) ∈
                G.request.labels) →
          ‖Complex.exp ((a : ℂ) *
                Complex.exp (((G.evaluation ()).logarithm sign p p).jet [] z)) *
              ((G.evaluation ()).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
              ((G.evaluation ()).raw sign
                (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z‖ ≤
            (K + ((Tr.truncation.terms.toList.filter (fun s => a < s)).length : ℝ) *
                Real.exp (G.coupled.bounds.constant *
                  G.test.path.enteringExceptional ⟨p.val + 1, hp⟩) +
              upgradeConstantSum G
                (Tr.truncation.terms.toList.filter (fun s => s < a)) up) *
              Real.exp (-precision * G.test.path.joinCost p z.re) := by
  obtain ⟨precision, hprec, far, hcontrol, hups, hpack⟩ :=
    exists_empty_isolation_requested_bound G hp hbudget sign hchild hK Tr ha hH up habs
  refine ⟨precision, hprec, far, hcontrol, hups, ?_⟩
  intro z hlabels hz hready hthin hpoint
  rw [← childIsolation_empty_scalar sign p ell a
    (childIsolation_selected_collar_evaluation G hp sign a hchild)
      ⟨hz, hready.1, hcontrol z.re hready.2⟩]
  exact hpack z hlabels hz hready hthin hpoint

/-- The same parent-collar bound, with the level-`p` logarithm replaced by
the geometric scale.
Source: 03-separation.tex:132–147,1080–1104. -/
theorem exists_empty_isolation_requested_geometric_bound
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (hp : p.val + 1 < m)
    {a budget : ℝ} (hbudget : a < budget) (sign : Bool)
    (hchild : (sign, PacketLabel.child p (prefixCoefficients ell p) a) ∈
      G.request.labels)
    {H : RateThreshold m} {K : ℝ} (hK : 0 ≤ K)
    (Tr : UniformTransition G.family G.evaluation
      (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) H K)
    (ha : a ∈ Tr.truncation.terms)
    (hH : ∀ u, G.control.far.threshold.Ready G.test.path u →
      H.Ready G.test.path u)
    (up : ∀ t ∈ Tr.truncation.terms.toList.filter (fun s => s < a),
      EarlierChildUpgrade G t)
    (habs : ∀ t (ht : t ∈ Tr.truncation.terms.toList.filter (fun s => s < a)),
      |a - t| * G.test.geometry.constant * G.test.geometry.epsilon p ≤
        (up t ht).precision / 4) :
    ∃ precision : ℝ, 0 < precision ∧
      ∃ far : CoupledFarThreshold G.coupled,
        (∀ u, far.threshold.Ready G.test.path u →
          G.control.far.threshold.Ready G.test.path u) ∧
        (∀ t (ht : t ∈ Tr.truncation.terms.toList.filter (fun s => s < a)) u,
          far.threshold.Ready G.test.path u →
            (up t ht).far.threshold.Ready G.test.path u) ∧
        ∀ (z : ℂ),
          (∀ t ∈ Tr.truncation.terms.toList.filter (fun s => a < s),
            (sign, PacketLabel.child p (prefixCoefficients ell p) t) ∈
              G.request.labels) →
          z ∈ (G.test.geometry.room sign p).collar →
          G.test.InWindow far.threshold z.re →
          (1 + G.test.geometry.error.value z.re) * G.test.path.rate p z.re *
              (G.test.geometry.room sign p).collarWidth z.re ≤
            G.test.geometry.epsilon p / (2 * G.test.path.rate p z.re) →
          (∀ t (ht : t ∈ Tr.truncation.terms.toList.filter (fun s => s < a)),
            z ∈ ((up t ht).selected.geometry.room sign p).fringe ∧
              ((up t ht).selected.geometry.room sign p).good z.re +
                ((up t ht).selected.geometry.room sign p).collarWidth z.re <
                  signedHeight sign z ∧
              (sign, PacketLabel.child p (prefixCoefficients ell p) t) ∈
                G.request.labels) →
          ‖Complex.exp ((a : ℂ) * (G.test.geometry.determination sign p).scale p z) *
              ((G.evaluation ()).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
              ((G.evaluation ()).raw sign
                (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z‖ ≤
            (K + ((Tr.truncation.terms.toList.filter (fun s => a < s)).length : ℝ) *
                Real.exp (G.coupled.bounds.constant *
                  G.test.path.enteringExceptional ⟨p.val + 1, hp⟩) +
              upgradeConstantSum G
                (Tr.truncation.terms.toList.filter (fun s => s < a)) up) *
              Real.exp (-precision * G.test.path.joinCost p z.re) := by
  obtain ⟨precision, hprec, far, hcontrol, hups, hpack⟩ :=
    exists_empty_isolation_requested_bound G hp hbudget sign hchild hK Tr ha hH up habs
  refine ⟨precision, hprec, far, hcontrol, hups, ?_⟩
  intro z hlabels hz hready hthin hpoint
  have hlog := (G.evaluation ()).logarithm_identity sign p p z hz.1
  unfold BandDetermination.scale
  rw [← hlog, ← childIsolation_empty_scalar sign p ell a
    (childIsolation_selected_collar_evaluation G hp sign a hchild)
      ⟨hz, hready.1, hcontrol z.re hready.2⟩]
  exact hpack z hlabels hz hready hthin hpoint

#print axioms collar_reference_log_bound
#print axioms next_log_gap_of_background
#print axioms next_scale_re_of_background
#print axioms exists_ordered_next_scale_bound
#print axioms exists_next_scale_re_of_packet_background
#print axioms exists_next_scale_re_join_decay
#print axioms exists_next_scale_re_le_multiple
#print axioms exists_later_raw_logPlus_le
#print axioms exists_later_raw_norm_le
#print axioms exists_later_raw_gap_on_thin_collar
#print axioms exists_later_raw_negative_gap_decay
#print axioms exists_later_child_raw_decay
#print axioms exists_later_transition_term_decay
#print axioms exists_later_transition_sum_decay
#print axioms exists_later_sum_with_tail
#print axioms exists_empty_isolation_later_bound
#print axioms earlier_upgrade_scaled_norm_le
#print axioms exists_empty_isolation_absorbed_bound
#print axioms earlier_child_collar_in_evaluation
#print axioms earlier_upgrade_evaluation_jet_eq
#print axioms earlier_upgrade_evaluation_scaled_norm_le
#print axioms exists_empty_isolation_identified_bound
#print axioms earlier_upgrade_labeled_jet_eq
#print axioms exists_empty_isolation_labeled_bound
#print axioms exists_empty_isolation_transition_bound
#print axioms childIsolation_selected_collar_evaluation
#print axioms exists_empty_isolation_requested_bound
#print axioms exists_empty_isolation_requested_scalar_bound
#print axioms exists_empty_isolation_requested_geometric_bound

end Hilbert16.ChildIsolation
