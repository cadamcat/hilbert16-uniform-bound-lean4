import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsPoint
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsRooms
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonLogRates
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonSideCosine
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonTails
/-!
# One threshold for crossed good contours and sides

Source: 02-flags.tex:581–597,672–690; 03-separation.tex:1080–1092.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {P : FreePath F}

/-- At a ready point, the rate of one band is at least any prescribed constant. -/
theorem readyFilter_speed_ge {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : Fin m) (t : ℝ) :
    ∀ᶠ x in readyFilter A, t ≤ (A.test x.1).path.rate i x.2 := by
  obtain ⟨expr, hexpr, hexpr_eq⟩ := A.speed_comparisons i
  have hgate : familyGate A (⟨[(expr.1, t)]⟩ : RateThreshold m) := by
    intro e' he'
    rw [List.mem_singleton] at he'
    subst he'
    exact ⟨expr, hexpr, rfl⟩
  refine readyFilter_mem_of _ (⟨[(expr.1, t)]⟩ : RateThreshold m) hgate (clockFree_singleton (by rw [hexpr_eq]; trivial)) ?_
  intro q u _ _ hx
  simp only [RateThreshold.Ready, List.mem_singleton, forall_eq] at hx
  simpa [hexpr_eq, RateExpression.eval] using hx

/-- The common rate lower bound holds at every band of a finite set. -/
theorem readyFilter_speed_ge_finset {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (s : Finset (Fin m)) (t : ℝ) :
    ∀ᶠ x in readyFilter A, ∀ i ∈ s, t ≤ (A.test x.1).path.rate i x.2 := by
  classical
  refine Finset.induction_on s ?_ ?_
  · exact Eventually.of_forall (fun x i hi => by simp at hi)
  · intro a s ha ih
    filter_upwards [readyFilter_speed_ge A a t, ih] with x hx hxs i hi
    rw [Finset.mem_insert] at hi
    rcases hi with rfl | hi
    · exact hx
    · exact hxs i hi

/-- At one band, each good contour lies below the other geometry's side, along `readyFilter`.
Source: 02-flags.tex:581–597,672–690; 03-separation.tex:1080–1092. -/
theorem uniform_goods_under_sides {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ)
    {lf : Filter (ℕ × ℝ)} (hl : lf ≤ readyFilter A)
    {P1 : ℕ → FreePath F} (G1 : ∀ q, AngularGeometry (P1 q))
    (hlog : ∀ q, (P1 q).referenceLog = (A.test q).path.referenceLog) (j : Fin m)
    {K W εlow : ℝ} {N : ℕ} (e : VanishingModulus) (hK : ∀ q, (G1 q).constant ≤ K)
    (hW : ∀ q, (G1 q).sideWeight ≤ W) (hWA : ∀ q, (A.test q).geometry.sideWeight ≤ W)
    (hN : ∀ q, (G1 q).polylogPower ≤ N) (he : ∀ q u, (G1 q).commonStart < u → (G1 q).error.value u ≤ e.value u)
    (hεlow : 0 < εlow) (hεA : ∀ q (i : Fin m), i ≤ j → εlow ≤ (A.test q).geometry.epsilon i)
    (hεG : ∀ q (i : Fin m), i ≤ j → εlow ≤ (G1 q).epsilon i)
    (hstart : ∀ᶠ x in lf, ∀ sign (i : Fin m), i ≤ j →
      ((A.test x.1).geometry.room sign i).start < x.2 ∧ ((G1 x.1).room sign i).start < x.2)
    {Csens : ℝ} (hC : 0 ≤ Csens)
    (hsens : ∀ᶠ x in lf, ∀ sign (j' l : Fin m) z, j' ≤ l →
      z ∈ ((A.test x.1).geometry.room sign j').domain → z ∈ ((G1 x.1).room sign j').domain →
      |z.im| ≤ 1 → z.re = x.2 →
      ‖((G1 x.1).determination sign j').logarithm l z -
          ((A.test x.1).geometry.determination sign j').logarithm l z‖ ≤
        Csens * (A.test x.1).path.rate l x.2 * |z.im| ^ 3) :
    ∀ᶠ x in lf, ∀ sign,
      ((A.test x.1).geometry.room sign j).good x.2 < ((G1 x.1).room sign j).side x.2 ∧
        ((G1 x.1).room sign j).good x.2 < ((A.test x.1).geometry.room sign j).side x.2 := by
  classical
  have hKG : 0 < K := (G1 0).constant_positive.trans_le (hK 0)
  set Tspeed : ℝ := max (max K (max A.commonBound 1))
      (max (4 * Csens * K ^ 3 / εlow) (4 * Csens * A.commonBound ^ 3 / εlow)) with hTspeed
  have hK_le : K ≤ Tspeed := by
    rw [hTspeed]
    exact (le_max_left K _).trans (le_max_left _ _)
  have hKA_le : A.commonBound ≤ Tspeed := by
    rw [hTspeed]
    exact ((le_max_left A.commonBound 1).trans (le_max_right K _)).trans (le_max_left _ _)
  have hone_le : (1 : ℝ) ≤ Tspeed := by
    rw [hTspeed]
    exact ((le_max_right A.commonBound 1).trans (le_max_right K _)).trans (le_max_left _ _)
  have hΛ4K_le : 4 * Csens * K ^ 3 / εlow ≤ Tspeed := by
    rw [hTspeed]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hΛ4A_le : 4 * Csens * A.commonBound ^ 3 / εlow ≤ Tspeed := by
    rw [hTspeed]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hnumK : 0 ≤ 4 * Csens * K ^ 3 :=
    mul_nonneg (by positivity) (pow_nonneg hKG.le 3)
  have hnumA : 0 ≤ 4 * Csens * A.commonBound ^ 3 :=
    mul_nonneg (by positivity) (pow_nonneg A.commonBound_positive.le 3)
  -- rate comparisons at all bands up to `j`
  have hrate : ∀ᶠ x in lf, ∀ (i : Fin m), i ≤ j →
      Tspeed ≤ (A.test x.1).path.rate i x.2 := by
    have h := readyFilter_speed_ge_finset A
      (Finset.univ.filter (fun i : Fin m => i ≤ j)) Tspeed
    filter_upwards [h.filter_mono hl] with x hx i hi
    exact hx i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  -- the side cosines of both families are small
  have hηG := Side.uniform_side_rate_cos A G1 hlog e hK hW hN he (δ := εlow / 4) (by positivity)
  have hηG' : ∀ᶠ x in lf, ∀ sign (i : Fin m), i ≤ j →
      (P1 x.1).rate i x.2 * Real.cos (ecPhase (G1 x.1) sign i i x.2
        (((G1 x.1).room sign i).side x.2)) ≤ εlow / 4 := by
    filter_upwards [hηG.filter_mono hl, hstart] with x hx hst sign i hi
    simpa [ecPhase] using hx sign i (hst sign i hi).2
  have hηA := Side.uniform_side_rate_cos A (fun q => (A.test q).geometry) (fun q => rfl)
    A.geometry_error A.geometry_bound hWA A.polylog_bound
    (fun q u hu => A.geometry_error_bound q u ((A.test q).cut_lt_of_commonStart_lt hu).le)
    (δ := εlow / 4) (by positivity)
  have hηA' : ∀ᶠ x in lf, ∀ sign (i : Fin m), i ≤ j →
      (A.test x.1).path.rate i x.2 * Real.cos (ecPhase (A.test x.1).geometry sign i i x.2
        (((A.test x.1).geometry.room sign i).side x.2)) ≤ εlow / 4 := by
    filter_upwards [hηA.filter_mono hl, hstart] with x hx hst sign i hi
    simpa [ecPhase] using hx sign i (hst sign i hi).1
  -- both vanishing errors are below one
  have herrA : ∀ᶠ x in lf, (A.test x.1).geometry.error.value x.2 < 1 := by
    filter_upwards [(ulog_readyFilter_of_atTop A
      (A.geometry_error.tends_zero.eventually (Iio_mem_nhds one_pos))).filter_mono hl, hstart]
      with x hx hst
    refine lt_of_le_of_lt (A.geometry_error_bound x.1 x.2
      ((A.test x.1).cut_lt_of_commonStart_lt (by
        rw [← (A.test x.1).geometry.common_start true j]; exact (hst true j le_rfl).1)).le) (hx ?_)
    refine lt_of_le_of_lt (A.test x.1).geometry.path_start ?_
    rw [← (A.test x.1).geometry.common_start true j]
    exact (hst true j le_rfl).1
  have herrG : ∀ᶠ x in lf, (G1 x.1).error.value x.2 < 1 := by
    filter_upwards [(ulog_readyFilter_of_atTop A
      (e.tends_zero.eventually (Iio_mem_nhds one_pos))).filter_mono hl, hstart] with x hx hst
    refine lt_of_le_of_lt (he x.1 x.2 (by
      rw [← (G1 x.1).common_start true j]; exact (hst true j le_rfl).2)) (hx ?_)
    refine lt_of_le_of_lt (A.test x.1).geometry.path_start ?_
    rw [← (A.test x.1).geometry.common_start true j]
    exact (hst true j le_rfl).1
  -- induction over the bands below `j`
  have hmain : ∀ N : ℕ, N ≤ j.val + 1 → ∀ᶠ x in lf,
      ∀ (i : Fin m), i.val < N → ∀ sign,
      ((A.test x.1).geometry.room sign i).good x.2 < ((G1 x.1).room sign i).side x.2 ∧
        ((G1 x.1).room sign i).good x.2 < ((A.test x.1).geometry.room sign i).side x.2 := by
    intro N
    induction N with
    | zero =>
      intro _
      exact Eventually.of_forall (fun x i hi => absurd hi (Nat.not_lt_zero i.val))
    | succ N ih =>
      intro hN
      have hprev := ih (by omega)
      have hNm : N < m := by omega
      have hiNj : (⟨N, hNm⟩ : Fin m) ≤ j := by
        rw [Fin.le_def]
        exact Nat.le_of_lt_succ hN
      filter_upwards [hprev, hstart, herrA, herrG, hηA', hηG', hrate, hsens]
        with x hprevx hstx herrAx herrGx hηAx hηGx hratex hsensx
      intro i hi sign
      by_cases hlt : i.val < N
      · exact hprevx i hlt sign
      · have hiv : i.val = N := by omega
        obtain rfl : i = ⟨N, hNm⟩ := Fin.ext hiv
        have hstartA : ((A.test x.1).geometry.room sign ⟨N, hNm⟩).start < x.2 :=
          (hstx sign ⟨N, hNm⟩ hiNj).1
        have hstartG : ((G1 x.1).room sign ⟨N, hNm⟩).start < x.2 :=
          (hstx sign ⟨N, hNm⟩ hiNj).2
        have hrateEqA : ∀ (i : Fin m) (u : ℝ),
            (A.test x.1).path.rate i u = (P1 x.1).rate i u := by
          intro i u
          simp only [FreePath.rate]
          rw [hlog x.1]
        have hrateEqG : ∀ (i : Fin m) (u : ℝ),
            (P1 x.1).rate i u = (A.test x.1).path.rate i u := by
          intro i u
          exact (hrateEqA i u).symm
        by_cases hle : ((G1 x.1).room sign ⟨N, hNm⟩).side x.2 ≤
            ((A.test x.1).geometry.room sign ⟨N, hNm⟩).side x.2
        · -- the foreign side is `G`'s side
          have hsideGpos : 0 < ((G1 x.1).room sign ⟨N, hNm⟩).side x.2 :=
            ec_side_pos _ hstartG
          have hupperA : ((A.test x.1).geometry.room sign ⟨N, hNm⟩).side x.2 <
              ((A.test x.1).geometry.room sign ⟨N, hNm⟩).upper x.2 :=
            ec_side_lt_upper _ hstartA
          have hmema := foreign_side_domain (A.test x.1).geometry (G1 x.1)
            (fun i hi => hstx sign i (hi.trans hiNj))
            (fun i hi => (hprevx i (by change i.val < N; exact hi) sign).1) hle
          have hclose : ∀ (sign' : Bool) (j' : Fin m) (v' : ℝ),
              atHeight sign' x.2 v' ∈ ((A.test x.1).geometry.room sign' j').domain →
              atHeight sign' x.2 v' ∈ ((G1 x.1).room sign' j').domain → |v'| ≤ 1 →
              |ecPhase (A.test x.1).geometry sign' j' j' x.2 v' -
                ecPhase (G1 x.1) sign' j' j' x.2 v'| ≤
                Csens * (A.test x.1).path.rate j' x.2 * |v'| ^ 3 := by
            intro sign' j' v' hmA hmG hv1
            have hnorm := hsensx sign' j' j' (atHeight sign' x.2 v') le_rfl hmA hmG
              (by rw [abs_im_atHeight]; exact hv1) (ec_atHeight_re sign' x.2 v')
            rw [abs_im_atHeight] at hnorm
            have hphase := phase_distance_le (A.test x.1).geometry (G1 x.1) sign' j' j' x.2 v'
            rw [norm_sub_rev] at hphase
            exact hphase.trans hnorm
          have hΛ4 : 4 * Csens * K ^ 3 / (A.test x.1).geometry.epsilon ⟨N, hNm⟩ ≤
              (A.test x.1).path.rate ⟨N, hNm⟩ x.2 := by
            refine (div_le_div_of_nonneg_left hnumK hεlow
              (hεA x.1 ⟨N, hNm⟩ hiNj)).trans ?_
            exact hΛ4K_le.trans (hratex ⟨N, hNm⟩ hiNj)
          have hKΛ : K ≤ (A.test x.1).path.rate ⟨N, hNm⟩ x.2 :=
            hK_le.trans (hratex ⟨N, hNm⟩ hiNj)
          have hηc : (P1 x.1).rate ⟨N, hNm⟩ x.2 *
              Real.cos (ecPhase (G1 x.1) sign ⟨N, hNm⟩ ⟨N, hNm⟩ x.2
                (((G1 x.1).room sign ⟨N, hNm⟩).side x.2)) ≤
              (A.test x.1).geometry.epsilon ⟨N, hNm⟩ / 4 := by
            refine (hηGx sign ⟨N, hNm⟩ hiNj).trans ?_
            have hε := hεA x.1 ⟨N, hNm⟩ hiNj
            linarith
          have hbeat : ((A.test x.1).geometry.room sign ⟨N, hNm⟩).good x.2 <
              ((G1 x.1).room sign ⟨N, hNm⟩).side x.2 :=
            ec_good_lt_foreign_side (A.test x.1).geometry (G1 x.1) hrateEqA hC (hK x.1)
              hclose hstartA hstartG herrAx herrGx hmema rfl hsideGpos hηc hΛ4 hKΛ
          have hother : ((G1 x.1).room sign ⟨N, hNm⟩).good x.2 <
              ((A.test x.1).geometry.room sign ⟨N, hNm⟩).side x.2 :=
            (ec_good_lt_side _ hstartG).trans_le hle
          exact ⟨hbeat, hother⟩
        · -- the foreign side is the own geometry's side
          have hge : ((A.test x.1).geometry.room sign ⟨N, hNm⟩).side x.2 ≤
              ((G1 x.1).room sign ⟨N, hNm⟩).side x.2 := le_of_not_ge hle
          have hsideApos : 0 < ((A.test x.1).geometry.room sign ⟨N, hNm⟩).side x.2 :=
            ec_side_pos _ hstartA
          have hupperG : ((G1 x.1).room sign ⟨N, hNm⟩).side x.2 <
              ((G1 x.1).room sign ⟨N, hNm⟩).upper x.2 :=
            ec_side_lt_upper _ hstartG
          have hmema := foreign_side_domain (G1 x.1) (A.test x.1).geometry
            (fun i hi => ⟨(hstx sign i (hi.trans hiNj)).2, (hstx sign i (hi.trans hiNj)).1⟩)
            (fun i hi => (hprevx i (by change i.val < N; exact hi) sign).2) hge
          have hclose : ∀ (sign' : Bool) (j' : Fin m) (v' : ℝ),
              atHeight sign' x.2 v' ∈ ((G1 x.1).room sign' j').domain →
              atHeight sign' x.2 v' ∈ ((A.test x.1).geometry.room sign' j').domain →
              |v'| ≤ 1 →
              |ecPhase (G1 x.1) sign' j' j' x.2 v' -
                ecPhase (A.test x.1).geometry sign' j' j' x.2 v'| ≤
                Csens * (P1 x.1).rate j' x.2 * |v'| ^ 3 := by
            intro sign' j' v' hmG hmA hv1
            have hnorm := hsensx sign' j' j' (atHeight sign' x.2 v') le_rfl hmA hmG
              (by rw [abs_im_atHeight]; exact hv1) (ec_atHeight_re sign' x.2 v')
            rw [abs_im_atHeight, ← hrateEqG j' x.2] at hnorm
            exact (phase_distance_le (G1 x.1) (A.test x.1).geometry sign' j' j' x.2 v').trans hnorm
          have hΛ4 : 4 * Csens * A.commonBound ^ 3 / (G1 x.1).epsilon ⟨N, hNm⟩ ≤
              (P1 x.1).rate ⟨N, hNm⟩ x.2 := by
            refine (div_le_div_of_nonneg_left hnumA hεlow
              (hεG x.1 ⟨N, hNm⟩ hiNj)).trans ?_
            exact hΛ4A_le.trans (by rw [← hrateEqA]; exact hratex ⟨N, hNm⟩ hiNj)
          have hKΛ : A.commonBound ≤ (P1 x.1).rate ⟨N, hNm⟩ x.2 :=
            hKA_le.trans (by rw [← hrateEqA]; exact hratex ⟨N, hNm⟩ hiNj)
          have hηc : (A.test x.1).path.rate ⟨N, hNm⟩ x.2 *
              Real.cos (ecPhase (A.test x.1).geometry sign ⟨N, hNm⟩ ⟨N, hNm⟩ x.2
                (((A.test x.1).geometry.room sign ⟨N, hNm⟩).side x.2)) ≤
              (G1 x.1).epsilon ⟨N, hNm⟩ / 4 := by
            refine (hηAx sign ⟨N, hNm⟩ hiNj).trans ?_
            have hε := hεG x.1 ⟨N, hNm⟩ hiNj
            linarith
          have hbeat : ((G1 x.1).room sign ⟨N, hNm⟩).good x.2 <
              ((A.test x.1).geometry.room sign ⟨N, hNm⟩).side x.2 :=
            ec_good_lt_foreign_side (G1 x.1) (A.test x.1).geometry hrateEqG hC
              (A.geometry_bound x.1) hclose hstartG hstartA herrGx herrAx hmema rfl
              hsideApos hηc hΛ4 hKΛ
          have hother : ((A.test x.1).geometry.room sign ⟨N, hNm⟩).good x.2 <
              ((G1 x.1).room sign ⟨N, hNm⟩).side x.2 :=
            (ec_good_lt_side _ hstartA).trans_le hge
          exact ⟨hother, hbeat⟩
  have hfin := hmain (j.val + 1) (by omega)
  filter_upwards [hfin] with x hx sign
  exact hx j (by omega) sign

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods
