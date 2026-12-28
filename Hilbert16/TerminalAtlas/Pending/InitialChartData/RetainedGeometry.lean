import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.TerminalAtlas.Pending.InitialChartData.RetainedRooms
/-! # Retained angular collars on a fixed path -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData.Retained

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

theorem exists_retainedCollars {P : FreePath F}
    (G Old : AngularGeometry P) (joins : Finset (Fin m)) (start : ℝ)
    (hGstart : G.commonStart ≤ start) (hOldstart : Old.commonStart ≤ start)
    (hconst : Old.constant ≤ G.constant)
    (heps : ∀ j ∈ joins, G.epsilon j = Old.epsilon j)
    (hgood : ∀ sign j, j ∈ joins → ∀ u, start < u →
      (G.room sign j).good u = (Old.room sign j).good u) :
    ∃ G' : AngularGeometry P,
      G'.commonStart = start ∧ G'.determination = G.determination ∧
      G'.constant = G.constant ∧ G'.sideWeight = G.sideWeight ∧
      G'.sidePower = G.sidePower ∧ G'.epsilon = G.epsilon ∧ G'.error = G.error ∧
      G'.jetOrder = G.jetOrder ∧ G'.polylogPower = G.polylogPower ∧
      G'.bufferPower = G.bufferPower ∧
      (∀ sign j, (G'.room sign j).good = (G.room sign j).good ∧
        (G'.room sign j).side = (G.room sign j).side ∧
        (G'.room sign j).sideWidth = (G.room sign j).sideWidth ∧
        (G'.room sign j).upper = (G.room sign j).upper) ∧
      (∀ sign j, (G'.room sign j).start = start) ∧
      (∀ sign j, j.val = 0 → (G'.room sign j).lower = (G.room sign j).lower) ∧
      (∀ sign j u, (G'.room sign j).collarWidth u ≤ (G.room sign j).collarWidth u) ∧
      (∀ sign j, j ∈ joins → ∀ u,
        (G'.room sign j).collarWidth u ≤ (Old.room sign j).collarWidth u) ∧
      (∀ sign j, (G'.room sign j).domain ⊆ (G.room sign j).domain) := by
  classical
  have hroomStartG : ∀ sign j, (G.room sign j).start ≤ start := by
    intro sign j
    rw [G.common_start]
    exact hGstart
  have hroomStartOld : ∀ sign j, (Old.room sign j).start ≤ start := by
    intro sign j
    rw [Old.common_start]
    exact hOldstart
  have hroomStartGlt : ∀ sign j u, start < u → (G.room sign j).start < u := by
    intro sign j u hu
    exact (hroomStartG sign j).trans_lt hu
  have hroomStartOldlt : ∀ sign j u, start < u → (Old.room sign j).start < u := by
    intro sign j u hu
    exact (hroomStartOld sign j).trans_lt hu
  have hcommonG : ∀ u, start < u → G.commonStart < u := fun u hu => hGstart.trans_lt hu
  have hcommonOld : ∀ u, start < u → Old.commonStart < u := fun u hu => hOldstart.trans_lt hu
  have hwidthle : ∀ sign j u, retainedRoomWidth G Old joins sign j u ≤
      (G.room sign j).collarWidth u := by
    intro sign j u
    exact retainedRoomWidth_le G Old joins sign j u
  obtain ⟨hwidthPositive, hsmall, hordered⟩ :=
    retainedRoom_preparation G Old joins start hGstart hOldstart hgood
  let R : (sign : Bool) → Fin m → BandRoom sign := fun sign j =>
    makeRetainedRoom G Old joins start sign j (hroomStartG sign j)
      (retainedRoomLower_continuous G Old joins sign j) (hwidthPositive sign j)
      (hsmall sign j) (hordered sign j)
  have hRstart : ∀ sign j, (R sign j).start = start := fun _ _ => rfl
  have hRgood : ∀ sign j, (R sign j).good = (G.room sign j).good := fun _ _ => rfl
  have hRside : ∀ sign j, (R sign j).side = (G.room sign j).side := fun _ _ => rfl
  have hRsideWidth : ∀ sign j, (R sign j).sideWidth = (G.room sign j).sideWidth := fun _ _ => rfl
  have hRlower_le : ∀ sign j u, (G.room sign j).lower u ≤
      retainedRoomLower G Old joins sign j u := by
    intro sign j u
    by_cases hj : 0 < j.val
    · let p : Fin m := ⟨j.val - 1, by omega⟩
      by_cases hp : p ∈ joins
      · simp [retainedRoomLower, hj, p, hp]
      · simp [retainedRoomLower, hj, p, hp]
    · simp [retainedRoomLower, hj]
  have hdom : ∀ sign j, (R sign j).domain ⊆ (G.room sign j).domain := by
    intro sign j z hz
    refine ⟨?_, ?_, hz.2.2⟩
    · rw [G.common_start]
      exact (hGstart.trans_lt hz.1)
    · exact (hRlower_le sign j z.re).trans_lt hz.2.1
  have hcollarSub : ∀ sign j, (R sign j).collar ⊆ (G.room sign j).collar := by
    intro sign j z hz
    refine ⟨hdom sign j hz.1, ?_⟩
    exact hz.2.trans_le (hwidthle sign j z.re)
  have hfringeSub : ∀ sign j, (R sign j).fringe ⊆ (G.room sign j).fringe := by
    intro sign j z hz
    refine ⟨hdom sign j hz.1, ?_, hz.2.2⟩
    have hw := hwidthle sign j z.re
    have hzlow : (G.room sign j).good z.re - retainedRoomWidth G Old joins sign j z.re <
        signedHeight sign z := by
      have hzlowR := hz.2.1
      change (G.room sign j).good z.re - (R sign j).collarWidth z.re < _ at hzlowR
      simpa [R, makeRetainedRoom] using hzlowR
    have hbound : (G.room sign j).good z.re - (G.room sign j).collarWidth z.re ≤
        (G.room sign j).good z.re - retainedRoomWidth G Old joins sign j z.re := by
      linarith
    exact hbound.trans_lt hzlow
  have hwidthLower : ∀ sign j u, start < u →
      G.epsilon j / (G.constant * (P.rate j u) ^ 2) ≤
        retainedRoomWidth G Old joins sign j u := by
    intro sign j u hu
    have hGwidth := G.collar_width_lower sign j u (hroomStartGlt sign j u hu)
    by_cases hj : j ∈ joins
    · have hr := G.rates_positive sign j u (hroomStartGlt sign j u hu)
      have hOldden := mul_pos Old.constant_positive (pow_pos hr 2)
      have hGdenle : Old.constant * (P.rate j u) ^ 2 ≤
          G.constant * (P.rate j u) ^ 2 :=
        mul_le_mul_of_nonneg_right hconst (sq_nonneg _)
      have hOldlower : G.epsilon j / (G.constant * (P.rate j u) ^ 2) ≤
          (Old.room sign j).collarWidth u := by
        rw [heps j hj]
        exact (div_le_div_of_nonneg_left (Old.epsilon_positive j).le hOldden hGdenle).trans
          (Old.collar_width_lower sign j u (hroomStartOldlt sign j u hu))
      simpa [retainedRoomWidth, hj] using le_min hGwidth hOldlower
    · simpa [retainedRoomWidth, hj] using hGwidth
  have hentering : ∀ sign (j : Fin m) (hj : 0 < j.val) u, start < u →
      retainedRoomLower G Old joins sign j u =
        (G.room sign ⟨j.val - 1, by omega⟩).good u -
          retainedRoomWidth G Old joins sign ⟨j.val - 1, by omega⟩ u := by
    intro sign j hj u hu
    let p : Fin m := ⟨j.val - 1, by omega⟩
    have hGentry := G.entering_boundary sign j hj u (hcommonG u hu)
    by_cases hp : p ∈ joins
    · have hOldentry := Old.entering_boundary sign j hj u (hcommonOld u hu)
      have hgoodp := hgood sign p hp u hu
      have hcalc : max ((G.room sign j).lower u) ((Old.room sign j).lower u) =
          (G.room sign p).good u - min ((G.room sign p).collarWidth u)
            ((Old.room sign p).collarWidth u) := by
        rw [hGentry, hOldentry, ← hgoodp, max_sub_sub_left]
      simpa [retainedRoomLower, retainedRoomWidth, hj, p, hp] using hcalc
    · simpa [retainedRoomLower, retainedRoomWidth, hj, p, hp] using hGentry
  have henterOverlap : ∀ (sign : Bool) (j : Fin m) (hj : 0 < j.val),
      (R sign ⟨j.val - 1, by omega⟩).collar ⊆ (R sign j).domain := by
    intro sign j hj z hz
    let p : Fin m := ⟨j.val - 1, by omega⟩
    have hGcollar := hcollarSub sign p hz
    have hGdom := G.entering_overlap sign j hj hGcollar
    have hu : start < z.re := by simpa [R, makeRetainedRoom] using hz.1.1
    refine ⟨hu, ?_, hGdom.2.2⟩
    change retainedRoomLower G Old joins sign j z.re < signedHeight sign z
    rw [hentering sign j hj z.re hu]
    have habs := (abs_lt.mp hz.2).1
    have habs' : -retainedRoomWidth G Old joins sign p z.re <
        signedHeight sign z - (G.room sign p).good z.re := by
      simpa [R, makeRetainedRoom] using habs
    linarith
  have hfringeOverlap : ∀ (sign : Bool) (j : Fin m) (hj : j.val + 1 < m),
      (R sign j).fringe ⊆ (R sign ⟨j.val + 1, hj⟩).domain := by
    intro sign j hj z hz
    have hGfringe := hfringeSub sign j hz
    have hGdom := G.fringe_overlap sign j hj hGfringe
    let next : Fin m := ⟨j.val + 1, hj⟩
    have hnextpos : 0 < next.val := Nat.succ_pos _
    have hu : start < z.re := by simpa [R, makeRetainedRoom] using hz.1.1
    refine ⟨hu, ?_, hGdom.2.2⟩
    change retainedRoomLower G Old joins sign next z.re < signedHeight sign z
    rw [hentering sign next hnextpos z.re hu]
    exact hz.2.1
  have hroot : ∀ j : Fin m, j.val = 0 → ∀ (sign : Bool) (u : ℝ),
      start < u → (u : ℂ) ∈ (R sign j).domain := by
    intro j hj sign u hu
    have hzG := G.root_ray j hj sign u (hroomStartGlt sign j u hu)
    have hzG' : (G.room sign j).start < u ∧
        (G.room sign j).lower u < signedHeight sign (u : ℂ) ∧
        signedHeight sign (u : ℂ) < (G.room sign j).upper u := by
      simpa [BandRoom.domain] using hzG
    have hlower : retainedRoomLower G Old joins sign j u = (G.room sign j).lower u := by
      simp [retainedRoomLower, hj]
    change start < u ∧ retainedRoomLower G Old joins sign j u <
      signedHeight sign (u : ℂ) ∧ signedHeight sign (u : ℂ) < (G.room sign j).upper u
    rw [hlower]
    exact ⟨hu, hzG'.2.1, hzG'.2.2⟩
  have hfirst : ∀ j : Fin m, j.val = 0 → ∀ (sign : Bool) (u : ℝ),
      start < u → -(R sign j).lower u ≤ (R (!sign) j).good u := by
    intro j hj sign u hu
    have h := G.first_lower j hj sign u (hcommonG u hu)
    have hlower : retainedRoomLower G Old joins sign j u = (G.room sign j).lower u := by
      simp [retainedRoomLower, hj]
    simpa [R, makeRetainedRoom, hlower] using h
  let G' : AngularGeometry P := {
    G with
    room := R
    commonStart := start
    path_start := G.path_start.trans hGstart
    bufferPower := G.bufferPower
    common_start := hRstart
    domain_inside := fun sign j z hz => G.domain_inside sign j (hdom sign j hz)
    path_domain := fun sign j z hz => G.path_domain sign j (hdom sign j hz)
    reference_positive := fun sign j i u hu =>
      G.reference_positive sign j i u (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu))
    real_rate_bounds := fun sign j i u hu =>
      G.real_rate_bounds sign j i u (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu))
    real_rate_order := fun sign j i l u hu hil =>
      G.real_rate_order sign j i l u (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu)) hil
    real_gap_bounds := fun sign j i l u hu hil =>
      G.real_gap_bounds sign j i l u (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu)) hil
    relative_gap_speed := fun sign j i hj u hu =>
      G.relative_gap_speed sign j i hj u (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu))
    reference_jet_bounds := fun sign j i r u hr hrle hu =>
      G.reference_jet_bounds sign j i r u hr hrle
        (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu))
    gap_jet_bounds := fun sign j i l r u hil hr hrle hu =>
      G.gap_jet_bounds sign j i l r u hil hr hrle
        (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu))
    second_rate_small := fun sign j i u hu =>
      G.second_rate_small sign j i u (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu))
    angular_width := fun sign j z hz => G.angular_width sign j z (hdom sign j hz)
    angular_real := fun sign j i z hji hz => G.angular_real sign j i z hji (hdom sign j hz)
    angular_imaginary := fun sign j i z hji hz => G.angular_imaginary sign j i z hji (hdom sign j hz)
    angular_gap := fun sign j i l z hji hil hz => G.angular_gap sign j i l z hji hil (hdom sign j hz)
    angular_speed := fun sign j i z hji hz => G.angular_speed sign j i z hji (hdom sign j hz)
    vertical_real_speed := fun sign j i z hji hz => G.vertical_real_speed sign j i z hji (hdom sign j hz)
    horizontal_phase := fun sign j => (G.horizontal_phase sign j).imp fun _ =>
      Exists.imp fun _ h z hz hU => h z (hdom sign j hz) hU
    free_path_jets := fun sign j l r z hjl hr hz => G.free_path_jets sign j l r z hjl hr (hdom sign j hz)
    collar_width_lower := fun sign j u hu => hwidthLower sign j u (by simpa [hRstart sign j] using hu)
    collar_width_upper := fun sign j u hu => by
      have huG := hroomStartGlt sign j u (by simpa [hRstart sign j] using hu)
      exact (hwidthle sign j u).trans (G.collar_width_upper sign j u huG)
    collar_width_quarter := fun sign j u hu => by
      have huG := hroomStartGlt sign j u (by simpa [hRstart sign j] using hu)
      exact (hwidthle sign j u).trans (G.collar_width_quarter sign j u huG)
    side_width_lower := fun sign j u hu => by
      have huG := hroomStartGlt sign j u (by simpa [hRstart sign j] using hu)
      exact G.side_width_lower sign j u huG
    rates_positive := fun sign j u hu =>
      G.rates_positive sign j u (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu))
    good_equation := fun sign j u hu =>
      G.good_equation sign j u (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu))
    good_phase := fun sign j u hu =>
      G.good_phase sign j u (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu))
    sideDefining := G.sideDefining
    side_equation := fun sign j u hu =>
      G.side_equation sign j u (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu))
    side_approximation := fun sign j z hz => G.side_approximation sign j z (hdom sign j hz)
    good_cost := fun sign j z hz => G.good_cost sign j z (hcollarSub sign j hz)
    retained_buffer := fun sign j i z hji hz => G.retained_buffer sign j i z hji (hdom sign j hz)
    side_buffer := fun sign j z hz => G.side_buffer sign j z (hfringeSub sign j hz)
    later_ratio := fun sign j i l z hji hil hz => G.later_ratio sign j i l z hji hil (hfringeSub sign j hz)
    later_join_cost := fun sign j i z hji hz => G.later_join_cost sign j i z hji (hcollarSub sign j hz)
    exceptional_speed_bound := fun sign j hj z hz => G.exceptional_speed_bound sign j hj z (hdom sign j hz)
    exceptional_large_speed := fun sign j hj u hu hlarge =>
      G.exceptional_large_speed sign j hj u (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu)) hlarge
    entering_boundary := hentering
    contours_nested := by
      intro sign j hj u hu
      have huG := hcommonG u hu
      have hnest := G.contours_nested sign j hj u huG
      have hw := hwidthle sign ⟨j.val + 1, hj⟩ u
      calc
        (R sign j).side u + (R sign j).sideWidth u =
            (G.room sign j).side u + (G.room sign j).sideWidth u := by rfl
        _ < (G.room sign ⟨j.val + 1, hj⟩).good u -
            (G.room sign ⟨j.val + 1, hj⟩).collarWidth u := hnest
        _ ≤ (R sign ⟨j.val + 1, hj⟩).good u -
            (R sign ⟨j.val + 1, hj⟩).collarWidth u := by
          have hwidthR : (R sign ⟨j.val + 1, hj⟩).collarWidth u ≤
              (G.room sign ⟨j.val + 1, hj⟩).collarWidth u := by
            simpa [R, makeRetainedRoom] using hw
          calc
            (G.room sign ⟨j.val + 1, hj⟩).good u -
                (G.room sign ⟨j.val + 1, hj⟩).collarWidth u ≤
              (G.room sign ⟨j.val + 1, hj⟩).good u -
                (R sign ⟨j.val + 1, hj⟩).collarWidth u := by linarith
            _ = (R sign ⟨j.val + 1, hj⟩).good u -
                (R sign ⟨j.val + 1, hj⟩).collarWidth u := by
              rw [hRgood sign ⟨j.val + 1, hj⟩]
    inward_positive := fun sign j z hz hbelow =>
      G.inward_positive sign j z (hdom sign j hz)
        (by simpa only [hRside sign j] using hbelow)
    inward_buffer := fun sign j z hz hbelow =>
      G.inward_buffer sign j z (hdom sign j hz)
        (by simpa only [hRside sign j] using hbelow)
    entering_overlap := henterOverlap
    fringe_overlap := hfringeOverlap
    root_ray := hroot
    first_lower := hfirst
  }
  refine ⟨G', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sign j
    exact ⟨rfl, rfl, rfl, rfl⟩
  · exact hRstart
  · intro sign j hj
    funext u
    simp [G', R, makeRetainedRoom, retainedRoomLower, hj]
  · exact hwidthle
  · intro sign j hj u
    simp [G', R, makeRetainedRoom, retainedRoomWidth, hj]
  · exact hdom

end Hilbert16.TerminalAtlas.InitialChartData.Retained
