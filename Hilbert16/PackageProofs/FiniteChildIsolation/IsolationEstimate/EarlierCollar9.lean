import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar1
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar7
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar8
/-!
# EarlierCollar

Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597,672–690,735–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open Classical Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {P : FreePath F}

theorem ec_all_goods_under_sides
    {P1 : FreePath F} (G0 : AngularGeometry P) (G1 : AngularGeometry P1)
    (hrate : ∀ i u, P.rate i u = P1.rate i u)
    {C : ℝ} (hC : 0 ≤ C) {U : ℝ}
    (hclose : ∀ (sign : Bool) (j : Fin m) (v u : ℝ),
      atHeight sign u v ∈ (G0.room sign j).domain →
      atHeight sign u v ∈ (G1.room sign j).domain → |v| ≤ 1 → U ≤ u →
      |ecPhase G0 sign j j u v - ecPhase G1 sign j j u v| ≤ C * P.rate j u * |v| ^ 3) :
    ∀ᶠ u in atTop, ∀ (j : Fin m) (sign : Bool),
      (G0.room sign j).good u < (G1.room sign j).side u ∧
      (G1.room sign j).good u < (G0.room sign j).side u := by
  set K := max G0.constant G1.constant
  have hK0 : G0.constant ≤ K := le_max_left _ _
  have hK1 : G1.constant ≤ K := le_max_right _ _
  set E := C * K ^ 3
  have herr : ∀ᶠ u in atTop, G0.error.value u < 1 / 25 ∧ G1.error.value u < 1 / 25 := by
    filter_upwards [
      G0.error.tends_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 25)),
      G1.error.tends_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 25))]
      with u h0 h1
    exact ⟨h0, h1⟩
  have hstarts : ∀ᶠ u in atTop, G0.commonStart < u ∧ G1.commonStart < u ∧ U ≤ u := by
    filter_upwards [eventually_gt_atTop G0.commonStart, eventually_gt_atTop G1.commonStart,
      eventually_ge_atTop U] with u a b c
    exact ⟨a, b, c⟩
  have hrate_large : ∀ᶠ u in atTop, ∀ j : Fin m,
      max (max K (1 : ℝ)) (max (4 * E / G0.epsilon j) (4 * E / G1.epsilon j)) ≤
        P.rate j u := by
    rw [eventually_all]
    intro j
    exact (G0.rate_diverges j).eventually_ge_atTop _
  have hη : ∀ᶠ u in atTop, ∀ (j : Fin m) (sign : Bool),
      P.rate j u * Real.cos (ecPhase G0 sign j j u ((G0.room sign j).side u)) ≤
        G1.epsilon j / 4 ∧
      P1.rate j u * Real.cos (ecPhase G1 sign j j u ((G1.room sign j).side u)) ≤
        G0.epsilon j / 4 := by
    rw [eventually_all]
    intro j
    rw [eventually_all]
    intro sign
    filter_upwards [
      (ec_side_rate_cos_tendsto G0 sign j).eventually
        (Iio_mem_nhds (div_pos (G1.epsilon_positive j) (by norm_num : (0 : ℝ) < 4))),
      (ec_side_rate_cos_tendsto G1 sign j).eventually
        (Iio_mem_nhds (div_pos (G0.epsilon_positive j) (by norm_num : (0 : ℝ) < 4)))]
      with u h0 h1
    exact ⟨h0.le, h1.le⟩
  have hcross : ∀ N, N ≤ m → ∀ᶠ u in atTop, ∀ (j : Fin m) (sign : Bool), j.val < N →
      (G0.room sign j).good u < (G1.room sign j).side u ∧
      (G1.room sign j).good u < (G0.room sign j).side u := by
    intro N
    induction N with
    | zero =>
      intro _
      exact Filter.Eventually.of_forall fun _ j _ hj => absurd hj (Nat.not_lt_zero _)
    | succ N ih =>
      intro hNm
      have hNle : N ≤ m := by omega
      filter_upwards [ih hNle, herr, hstarts, hrate_large, hη] with u hprev herru hst hΛu hηu
      intro j sign hj
      by_cases hlt : j.val < N
      · exact hprev j sign hlt
      · have hjv : j.val = N := by omega
        have hstart0 : (G0.room sign j).start < u := by rw [G0.common_start]; exact hst.1
        have hstart1 : (G1.room sign j).start < u := by rw [G1.common_start]; exact hst.2.1
        have herr0 : G0.error.value u < 1 := lt_trans herru.1 (by norm_num)
        have herr1 : G1.error.value u < 1 := lt_trans herru.2 (by norm_num)
        have hΛj := hΛu j
        have hKΛ : K ≤ P.rate j u :=
          le_trans (le_max_left K (1 : ℝ)) (le_trans (le_max_left _ _) hΛj)
        have h40 : 4 * C * K ^ 3 / G0.epsilon j ≤ P.rate j u := by
          have hE : 4 * E / G0.epsilon j ≤ P.rate j u :=
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hΛj)
          simpa [E, mul_assoc] using hE
        have h41 : 4 * C * K ^ 3 / G1.epsilon j ≤ P.rate j u := by
          have hE : 4 * E / G1.epsilon j ≤ P.rate j u :=
            le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hΛj)
          simpa [E, mul_assoc] using hE
        have hside0 : 0 < (G0.room sign j).side u := by
          rcases (G0.room sign j).ordered u hstart0 with ⟨_, hmid, _⟩
          linarith [hmid, ((G0.room sign j).collar_small u hstart0).1,
            (G0.room sign j).collar_positive u hstart0, (G0.room sign j).side_positive u hstart0]
        have hside1 : 0 < (G1.room sign j).side u := by
          rcases (G1.room sign j).ordered u hstart1 with ⟨_, hmid, _⟩
          linarith [hmid, ((G1.room sign j).collar_small u hstart1).1,
            (G1.room sign j).collar_positive u hstart1, (G1.room sign j).side_positive u hstart1]
        have hupper0 : (G0.room sign j).side u < (G0.room sign j).upper u := by
          rcases (G0.room sign j).ordered u hstart0 with ⟨_, _, hup⟩
          linarith [hup, (G0.room sign j).side_positive u hstart0]
        have hupper1 : (G1.room sign j).side u < (G1.room sign j).upper u := by
          rcases (G1.room sign j).ordered u hstart1 with ⟨_, _, hup⟩
          linarith [hup, (G1.room sign j).side_positive u hstart1]
        rcases le_total ((G1.room sign j).side u) ((G0.room sign j).side u) with hle | hge
        · have hvmem : atHeight sign u ((G1.room sign j).side u) ∈ (G0.room sign j).domain := by
            refine (ec_atHeight_mem_band_iff _ _ _).2 ⟨hstart0, ?_, hle.trans_lt hupper0⟩
            by_cases hj0 : j.val = 0
            · have hray := G0.root_ray j hj0 sign u hstart0
              have hmem0 : atHeight sign u 0 ∈ (G0.room sign j).domain := by
                simpa [atHeight] using hray
              have hlow : (G0.room sign j).lower u < 0 :=
                ((ec_atHeight_mem_band_iff _ u 0).1 hmem0).2.1
              linarith
            · have hjpos : 0 < j.val := by omega
              let i : Fin m := ⟨j.val - 1, by omega⟩
              have hi : i.val < N := by
                have : i.val = j.val - 1 := by simp [i]
                omega
              have hloweq := G0.entering_boundary sign j hjpos u hst.1
              have hi_eq : (⟨j.val - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp [i])
              simp only [hi_eq] at hloweq
              have hstarti0 : (G0.room sign i).start < u := by rw [G0.common_start]; exact hst.1
              have hstarti1 : (G1.room sign i).start < u := by rw [G1.common_start]; exact hst.2.1
              have hgood : (G0.room sign i).good u < (G1.room sign i).side u :=
                (hprev i sign hi).1
              have hlt : i.val + 1 < m := by
                have : i.val + 1 = j.val := by simp [i]; omega
                omega
              have hcon := G1.contours_nested sign i hlt u hst.2.1
              have hidx : (⟨i.val + 1, hlt⟩ : Fin m) = j := Fin.ext (by simp [i]; omega)
              simp only [hidx] at hcon
              have hswi := (G1.room sign i).side_positive u hstarti1
              have hcon' : (G1.room sign i).side u + (G1.room sign i).sideWidth u <
                  (G1.room sign j).good u - (G1.room sign j).collarWidth u := by
                simpa [hidx] using hcon
              have hbelow : (G1.room sign i).side u <
                  (G1.room sign j).good u - (G1.room sign j).collarWidth u := by
                linarith [hcon', hswi]
              have hmid : (G1.room sign j).good u - (G1.room sign j).collarWidth u <
                  (G1.room sign j).side u := by
                rcases (G1.room sign j).ordered u hstart1 with ⟨_, hmidord, _⟩
                linarith [hmidord, (G1.room sign j).collar_positive u hstart1,
                  (G1.room sign j).side_positive u hstart1]
              have hcw : 0 ≤ (G0.room sign i).collarWidth u :=
                ((G0.room sign i).collar_positive u hstarti0).le
              rw [hloweq]
              linarith
          have hbeat := ec_good_lt_foreign_side G0 G1 hrate hC hK1 hclose hstart0 hstart1
            herr0 herr1 hvmem rfl hside1 (hηu j sign).2 h40 hKΛ hst.2.2
          have hgood1 : (G1.room sign j).good u < (G1.room sign j).side u := by
            have hord := (G1.room sign j).ordered u hstart1
            linarith [(G1.room sign j).collar_positive u hstart1,
              (G1.room sign j).side_positive u hstart1]
          exact ⟨hbeat, hgood1.trans_le hle⟩
        · have hvmem : atHeight sign u ((G0.room sign j).side u) ∈ (G1.room sign j).domain := by
            refine (ec_atHeight_mem_band_iff _ _ _).2 ⟨hstart1, ?_, hge.trans_lt hupper1⟩
            by_cases hj0 : j.val = 0
            · have hray := G1.root_ray j hj0 sign u hstart1
              have hmem0 : atHeight sign u 0 ∈ (G1.room sign j).domain := by
                simpa [atHeight] using hray
              have hlow : (G1.room sign j).lower u < 0 :=
                ((ec_atHeight_mem_band_iff _ u 0).1 hmem0).2.1
              linarith
            · have hjpos : 0 < j.val := by omega
              let i : Fin m := ⟨j.val - 1, by omega⟩
              have hi : i.val < N := by
                have : i.val = j.val - 1 := by simp [i]
                omega
              have hloweq := G1.entering_boundary sign j hjpos u hst.2.1
              have hi_eq : (⟨j.val - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp [i])
              simp only [hi_eq] at hloweq
              have hstarti0 : (G0.room sign i).start < u := by rw [G0.common_start]; exact hst.1
              have hstarti1 : (G1.room sign i).start < u := by rw [G1.common_start]; exact hst.2.1
              have hgood : (G1.room sign i).good u < (G0.room sign i).side u :=
                (hprev i sign hi).2
              have hlt : i.val + 1 < m := by
                have : i.val + 1 = j.val := by simp [i]; omega
                omega
              have hcon := G0.contours_nested sign i hlt u hst.1
              have hidx : (⟨i.val + 1, hlt⟩ : Fin m) = j := Fin.ext (by simp [i]; omega)
              simp only [hidx] at hcon
              have hswi := (G0.room sign i).side_positive u hstarti0
              have hcon' : (G0.room sign i).side u + (G0.room sign i).sideWidth u <
                  (G0.room sign j).good u - (G0.room sign j).collarWidth u := by
                simpa [hidx] using hcon
              have hbelow : (G0.room sign i).side u <
                  (G0.room sign j).good u - (G0.room sign j).collarWidth u := by
                linarith [hcon', hswi]
              have hmid : (G0.room sign j).good u - (G0.room sign j).collarWidth u <
                  (G0.room sign j).side u := by
                rcases (G0.room sign j).ordered u hstart0 with ⟨_, hmidord, _⟩
                linarith [hmidord, (G0.room sign j).collar_positive u hstart0,
                  (G0.room sign j).side_positive u hstart0]
              have hcw : 0 ≤ (G1.room sign i).collarWidth u :=
                ((G1.room sign i).collar_positive u hstarti1).le
              rw [hloweq]
              linarith
          have hclose' : ∀ (sign : Bool) (j : Fin m) (v u : ℝ),
              atHeight sign u v ∈ (G1.room sign j).domain →
              atHeight sign u v ∈ (G0.room sign j).domain → |v| ≤ 1 → U ≤ u →
              |ecPhase G1 sign j j u v - ecPhase G0 sign j j u v| ≤
                C * P1.rate j u * |v| ^ 3 := by
            intro sign j v u hm1 hm0 hvabs hU
            rw [abs_sub_comm]
            simpa [hrate j u] using hclose sign j v u hm0 hm1 hvabs hU
          have h41' : 4 * C * K ^ 3 / G1.epsilon j ≤ P1.rate j u := by
            simpa [hrate j u] using h41
          have hKΛ' : K ≤ P1.rate j u := by simpa [hrate j u] using hKΛ
          have hbeat := ec_good_lt_foreign_side G1 G0 (fun i u => (hrate i u).symm) hC hK0
            hclose' hstart1 hstart0 herr1 herr0 hvmem rfl hside0 (hηu j sign).1 h41' hKΛ' hst.2.2
          have hgood0 : (G0.room sign j).good u < (G0.room sign j).side u := by
            have hord := (G0.room sign j).ordered u hstart0
            linarith [(G0.room sign j).collar_positive u hstart0,
              (G0.room sign j).side_positive u hstart0]
          exact ⟨hgood0.trans_le hge, hbeat⟩
  filter_upwards [hcross m le_rfl] with u hu
  intro j sign
  exact hu j sign j.isLt

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
