import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.FirstLower
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryBounds
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
import Hilbert16.PackageProofs.RetainedContours.Construction.Nesting
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart2
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart3
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

namespace Setup

/-- The assembled angular geometry. -/
def geometry (T : Setup H) (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S)
    (hSP : P.start ≤ S)
    (hdom : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ T.w)
    (E : VanishingModulus) (hE : ErrorControl T E) : AngularGeometry P where
  room := T.room hc hS
  commonStart := S
  common_start := fun _ _ => rfl
  path_start := hSP
  determination := D
  domain_inside := fun σ j z hz => by
    obtain ⟨hz', hu0, hta, -⟩ := room_point hc hS hz
    rw [hz']; exact mem_det H σ j (T.start_lt hu0) (in_range (T.reg hu0) T.hw hta)
  path_domain := fun σ j z hz => H.path_domain j (room_point hc hS hz).2.2.2
  sideWeight := T.w
  sideWeight_positive := by linarith [T.hwt]
  sideWeight_large := T.hwt
  dependency_dominance := hdom
  sidePower := T.K
  sidePower_lower := T.hK2
  sidePower_upper := T.hK4
  epsilon := T.ε
  epsilon_positive := T.ε_pos
  constant := T.Cg
  constant_positive := by linarith [T.Cg_ge.1]
  bufferPower := 8
  error := E
  jetOrder := N
  polylogPower := T.Pw
  reference_diverges := H.diverges
  rate_diverges := H.rate_diverges
  gap_diverges := H.gap_diverges
  reference_positive := fun σ j i u hu => (H.positive i u (T.start_lt (hS.trans hu))).1
  real_rate_bounds := fun σ j i u hu => by
    have hu0 := hS.trans hu
    have hb := H.first_bounds i u (T.start_lt hu0)
    have hf := (H.positive i u (T.start_lt hu0)).1
    refine ⟨?_, hb.2.trans (poly_mono HC_pos.le T.HC_le_Cg T.hP hf.le)⟩
    have := T.Cg_ge4
    calc P.referenceLog i u / T.Cg ≤ P.referenceLog i u / 2 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      _ ≤ _ := hb.1
  real_rate_order := fun σ j i l u hu hil => H.rate_order i l u hil (T.start_lt (hS.trans hu))
  real_gap_bounds := fun σ j i l u hu hil => by
    have hu0 := hS.trans hu
    have hb := H.gaps i l u hil (T.start_lt hu0)
    have hG := (T.reg hu0).gap_ge hil
    refine ⟨?_, hb.2.trans (poly_mono HC_pos.le T.HC_le_Cg T.hP (by linarith))⟩
    have := T.Cg_ge4
    calc (P.referenceLog i u - P.referenceLog l u) / T.Cg ≤
          (P.referenceLog i u - P.referenceLog l u) / 2 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      _ ≤ _ := hb.1
  relative_gap_speed := fun σ j i h u hu => by
    have hu0 := hS.trans hu
    have hb := H.adjacent_speed i h u (T.start_lt hu0)
    have hΛ := (T.reg hu0).rate_pos' ⟨i.val + 1, h⟩
    exact hb.trans (mul_le_mul_of_nonneg_right T.HC_le_Cg hΛ.le)
  reference_jet_bounds := fun σ j i r u hr hrN hu => by
    have hu0 := hS.trans hu
    have hf := (H.positive i u (T.start_lt hu0)).1
    exact (H.jets i r u hr hrN (T.start_lt hu0)).trans
      (poly_mono HC_pos.le T.HC_le_Cg T.hP hf.le)
  gap_jet_bounds := fun σ j i l r u hil hr hrN hu => by
    have hu0 := hS.trans hu
    have hG := (T.reg hu0).gap_ge hil
    exact (H.gap_jets i l r u hil hr hrN (T.start_lt hu0)).trans
      (poly_mono HC_pos.le T.HC_le_Cg T.hP (by linarith))
  second_rate_small := fun σ j i u hu => by
    have hu0 := hS.trans hu
    exact (H.second_small i u (T.start_lt hu0)).trans
      (mul_le_mul_of_nonneg_right (hE.angular u hu0) (sq_nonneg _))
  angular_width := fun σ j z hz => by
    obtain ⟨hz', hu0, hta, -⟩ := room_point hc hS hz
    have hΛ := (T.reg hu0).rate_pos' j
    have him : |z.im| = |signedHeight σ z| := by
      rw [signedHeight, abs_mul, abs_lateralSign, one_mul]
    rw [him]
    refine hta.trans (div_le_div_of_nonneg_right ?_ hΛ.le)
    linarith [T.Cg_ge.1]
  angular_real := fun σ j i z hji hz => by
    obtain ⟨-, hu0, -, hr⟩ := room_point hc hS hz
    exact (H.angular_real σ j i z hji hr).trans (hE.angular _ hu0)
  angular_imaginary := fun σ j i z hji hz => by
    obtain ⟨-, hu0, -, hr⟩ := room_point hc hS hz
    have hΛ := (T.reg hu0).rate_pos' i
    exact (H.angular_imaginary σ j i z hji hr).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hE.angular _ hu0) (abs_nonneg _)) hΛ.le)
  angular_gap := fun σ j i l z hji hil hz => by
    obtain ⟨-, hu0, -, hr⟩ := room_point hc hS hz
    have hΛ : 0 ≤ P.rate i z.re - P.rate l z.re := by linarith [(T.reg hu0).rate_lt hil]
    exact (H.angular_gap σ j i l z hji hil hr).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hE.angular _ hu0) (abs_nonneg _)) hΛ)
  angular_speed := fun σ j i z hji hz => by
    obtain ⟨-, hu0, -, hr⟩ := room_point hc hS hz
    have hΛ := (T.reg hu0).rate_pos' i
    exact (H.angular_speed σ j i z hji hr).trans
      (mul_le_mul_of_nonneg_right (hE.angular _ hu0) hΛ.le)
  vertical_real_speed := fun σ j i z hji hz => by
    obtain ⟨-, hu0, -, hr⟩ := room_point hc hS hz
    have hΛ := (T.reg hu0).rate_pos' i
    exact (H.vertical_real_speed σ j i z hji hr).trans
      (mul_le_mul_of_nonneg_right (hE.angular _ hu0) hΛ.le)
  horizontal_phase := fun σ j => (H.horizontal_phase σ j).imp fun _ =>
    Exists.imp fun _ h z hz hU => h z (room_point hc hS hz).2.2.2 hU
  free_path_jets := fun σ j l r z hjl hr hz => by
    obtain ⟨-, hu0, -, hrange⟩ := room_point hc hS hz
    have hf := (H.positive (F.freeNode l) z.re (T.start_lt hu0)).1
    refine (H.free_jets j l r z hjl hr hrange).trans (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_right T.HC_le_Cg (by linarith)
  collar_width_lower := fun σ j u hu => by
    have hu0 := hS.trans hu
    have hΛ := (T.reg hu0).rate_pos' j
    have := T.Cg_ge4
    show T.ε j / (T.Cg * P.rate j u ^ 2) ≤ T.ε j / (4 * P.rate j u ^ 2)
    exact div_le_div_of_nonneg_left (T.ε_pos j).le (by positivity)
      (mul_le_mul_of_nonneg_right this (by positivity))
  collar_width_upper := fun σ j u hu => by
    have hu0 := hS.trans hu
    have hΛ := (T.reg hu0).rate_pos' j
    have := T.Cg_ge4
    show T.ε j / (4 * P.rate j u ^ 2) ≤ T.Cg * T.ε j / P.rate j u ^ 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hε := T.ε_pos j
    have : 0 ≤ T.ε j * P.rate j u ^ 2 := by positivity
    nlinarith
  collar_width_quarter := fun σ j u hu => le_rfl
  side_width_lower := fun σ j u hu => le_refl _
  rates_positive := fun σ j u hu => (T.reg (hS.trans hu)).rate_pos' j
  good_equation := fun σ j u hu => by
    have hu' : S < u := hu
    have hu0 := hS.trans hu'
    show Real.cos (((D σ j).logarithm j (atHeight σ u (frz (T.good σ j) S u))).im) =
      T.ε j / P.rate j u
    rw [frz_of_le hu'.le]; exact (T.good_eq σ j hu0).1
  good_phase := fun σ j u hu => by
    have hu' : S < u := hu
    have hu0 := hS.trans hu'
    show 0 < lateralSign σ * ((D σ j).logarithm j (atHeight σ u (frz (T.good σ j) S u))).im ∧
      lateralSign σ * ((D σ j).logarithm j (atHeight σ u (frz (T.good σ j) S u))).im < Real.pi / 2
    rw [frz_of_le hu'.le]; exact (T.good_eq σ j hu0).2
  sideDefining := fun σ j z => (D σ j).barrier j T.w T.K z
  side_equation := fun σ j u hu => by
    have hu' : S < u := hu
    have hu0 := hS.trans hu'
    show ((D σ j).barrier j T.w T.K (atHeight σ u (frz (T.side σ j) S u))).re = 0
    rw [frz_of_le hu'.le]; exact (T.side_spec σ j hu0).2.2
  side_approximation := fun σ j z hz => by
    simp only [sub_self, norm_zero]; exact E.nonnegative _
  good_cost := fun σ j z hz => by
    obtain ⟨hzd, hzc⟩ := hz
    obtain ⟨hz', hu0, hta, -⟩ := room_point hc hS hzd
    have hS1 : S ≤ z.re := (mem_room hc hS hzd).1.le
    have hcol : |signedHeight σ z - T.good σ j z.re| < T.cw j z.re := by
      have := hzc; simp only [room, frz_of_le hS1] at this; exact this
    have key := T.good_cost σ j hu0 hcol
    rwa [atHeight_signedHeight] at key
  retained_buffer := fun σ j i z hji hz => by
    obtain ⟨hz', hu0, -, -⟩ := room_point hc hS hz
    have hIn := (mem_room hc hS hz).2.2.2.2
    have key := T.retained σ hji hu0 hIn
    rw [atHeight_signedHeight] at key
    rw [FreePath.scale]; exact key
  side_buffer := geometry_side_buffer T hc hS E hE
  later_ratio := geometry_later_ratio T hc hS E hE
  later_join_cost := geometry_later_join_cost T hc hS E hE
  exceptional_speed_bound := geometry_exceptional_speed_bound T hc hS E hE
  exceptional_large_speed := fun σ j h u hu hlt => by
    have hu0 := hS.trans hu
    have hlt' : H.constant < P.enteringExceptional j := lt_of_le_of_lt T.HC_le_Cg hlt
    refine le_trans ?_ (H.exceptional_speed j h u (T.start_lt hu0) hlt')
    exact div_le_div_of_nonneg_left (by positivity) HC_pos T.HC_le_Cg
  entering_boundary := fun σ j h u hu => by
    have hu' : S < u := hu
    show frz (T.lowerF σ j) S u = frz (T.good σ ⟨j.val - 1, by omega⟩) S u -
      T.cw ⟨j.val - 1, by omega⟩ u
    rw [frz_of_le hu'.le, frz_of_le hu'.le]
    unfold lowerF
    rw [dif_neg (by omega)]
  contours_nested := fun σ j h u hu => by
    have hu' : S < u := hu
    show frz (T.side σ j) S u + T.sw j u <
      frz (T.good σ ⟨j.val + 1, h⟩) S u - T.cw ⟨j.val + 1, h⟩ u
    rw [frz_of_le hu'.le, frz_of_le hu'.le]
    exact T.nested hc σ j h (hS.trans hu')
  inward_positive := fun σ j z hz hlt => by
    obtain ⟨hz', hu0, -, -⟩ := room_point hc hS hz
    have hS1 : S ≤ z.re := (mem_room hc hS hz).1.le
    have hIn := (mem_room hc hS hz).2.2.2.2
    have hside : signedHeight σ z < T.side σ j z.re := by
      have := hlt; simp only [room, frz_of_le hS1] at this; exact this
    show 0 < ((D σ j).barrier j T.w T.K z).re
    have key := T.inward_pos σ j hu0 hIn hside
    rwa [atHeight_signedHeight] at key
  inward_buffer := geometry_inward_buffer T hc hS E hE
  entering_overlap := geometry_entering_overlap T hc hS E hE
  fringe_overlap := geometry_fringe_overlap T hc hS E hE
  first_lower := fun j hj σ u hu => T.frz_first_lower j hj σ hS hu
  root_ray := fun j hj σ u hu => by
    have hu' : S < u := hu
    have hu0 := hS.trans hu'
    have hg := T.good_pos σ j hu0
    have hup := (T.lroot_spec σ j 3 hu0).1
    refine ⟨hu', ?_, ?_⟩
    · simp only [room, frz_of_le hu'.le, signedHeight, Complex.ofReal_im, mul_zero,
        Complex.ofReal_re]
      unfold lowerF
      rw [dif_pos hj]
      linarith
    · simp only [room, frz_of_le hu'.le, signedHeight, Complex.ofReal_im, mul_zero,
        Complex.ofReal_re]
      unfold upr; exact hup

end Setup

end Hilbert16.PackageProofs.RetainedContours
