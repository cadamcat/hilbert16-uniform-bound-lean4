import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagContours.PhaseRoot
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryWithRooms
/-! # Thinner rooms of an angular geometry

The angular rooms can be thinned over their sides, and the first rooms can be cut below the real ray, without a change of
the good contours, the sides, the collars or the determinations. The new rooms have any larger buffer power, and the lower
edge of the first rooms is raised to any continuous edge below the real ray. The buffer power enters the geometry only
through lower bounds which a larger power weakens, so the rooms may also keep their sides, side widths and upper edges
and change only the buffer power and the first lower edge.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–147,276–277`; `04-calculus.tex:46–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- A geometry with thinner rooms: the same contours, sides, collars, determinations and constants, a larger buffer power
and a higher lower edge of the first rooms. Source: `02-flags.tex:581–634`; `03-separation.tex:91–147,276–277`. -/
structure ThinnerRooms {P : FreePath F} (G G' : AngularGeometry P) (power : ℕ) (edge : ℝ → ℝ) : Prop where
  start : G'.commonStart = G.commonStart
  determination : G'.determination = G.determination
  sideDefining : G'.sideDefining = G.sideDefining
  sideWeight : G'.sideWeight = G.sideWeight
  sidePower : G'.sidePower = G.sidePower
  epsilon : G'.epsilon = G.epsilon
  constant : G'.constant = G.constant
  error : G'.error = G.error
  jetOrder : G'.jetOrder = G.jetOrder
  polylogPower : G'.polylogPower = G.polylogPower
  bufferPower : G'.bufferPower = power
  good : ∀ sign j, (G'.room sign j).good = (G.room sign j).good
  side : ∀ sign j, (G'.room sign j).side = (G.room sign j).side
  collarWidth : ∀ sign j, (G'.room sign j).collarWidth = (G.room sign j).collarWidth
  domains : ∀ sign j, (G'.room sign j).domain ⊆ (G.room sign j).domain
  outer : ∀ sign j u, G'.commonStart < u →
    (G'.room sign j).upper u ≤ (G'.room sign j).side u + 2 * (G'.room sign j).sideWidth u ∧
      (G'.room sign j).sideWidth u ≤ 2 / (G'.constant * P.rate j u * (1 + P.referenceLog j u) ^ G'.bufferPower)
  lower : ∀ sign (j : Fin m) u, G'.commonStart < u → (G.room sign j).lower u ≤ (G'.room sign j).lower u
  first : ∀ sign (j : Fin m), j.val = 0 → ∀ u, (G'.room sign j).lower u = max ((G.room sign j).lower u) (edge u)

/-- A geometry with smaller rooms: the same contours, sides, collars, determinations and constants, a given buffer power,
smaller domains and a higher lower edge of the first rooms. Source: `02-flags.tex:581–634`; `03-separation.tex:91–147`. -/
structure SubRooms {P : FreePath F} (G G' : AngularGeometry P) (power : ℕ) (edge : ℝ → ℝ) : Prop where
  start : G'.commonStart = G.commonStart
  determination : G'.determination = G.determination
  sideDefining : G'.sideDefining = G.sideDefining
  sideWeight : G'.sideWeight = G.sideWeight
  sidePower : G'.sidePower = G.sidePower
  epsilon : G'.epsilon = G.epsilon
  constant : G'.constant = G.constant
  error : G'.error = G.error
  jetOrder : G'.jetOrder = G.jetOrder
  polylogPower : G'.polylogPower = G.polylogPower
  bufferPower : G'.bufferPower = power
  good : ∀ sign j, (G'.room sign j).good = (G.room sign j).good
  side : ∀ sign j, (G'.room sign j).side = (G.room sign j).side
  collarWidth : ∀ sign j, (G'.room sign j).collarWidth = (G.room sign j).collarWidth
  domains : ∀ sign j, (G'.room sign j).domain ⊆ (G.room sign j).domain
  lower : ∀ sign (j : Fin m) u, G'.commonStart < u → (G.room sign j).lower u ≤ (G'.room sign j).lower u
  first : ∀ sign (j : Fin m), j.val = 0 → ∀ u, (G'.room sign j).lower u = max ((G.room sign j).lower u) (edge u)

/-- Thinner rooms are smaller rooms. -/
theorem ThinnerRooms.toSubRooms {P : FreePath F} {G G' : AngularGeometry P} {power : ℕ} {edge : ℝ → ℝ}
    (h : ThinnerRooms G G' power edge) : SubRooms G G' power edge :=
  ⟨h.start, h.determination, h.sideDefining, h.sideWeight, h.sidePower, h.epsilon, h.constant, h.error, h.jetOrder,
    h.polylogPower, h.bufferPower, h.good, h.side, h.collarWidth, h.domains, h.lower, h.first⟩

/-- A geometry with buffered rooms: smaller rooms with the same side widths and upper edges, so that only the buffer
power and the lower edge of the first rooms change. Source: `02-flags.tex:581–634`; `03-separation.tex:91–147,276–277`. -/
structure BufferedRooms {P : FreePath F} (G G' : AngularGeometry P) (power : ℕ) (edge : ℝ → ℝ) : Prop where
  sub : SubRooms G G' power edge
  sideWidth : ∀ sign j, (G'.room sign j).sideWidth = (G.room sign j).sideWidth
  upper : ∀ sign j, (G'.room sign j).upper = (G.room sign j).upper
  later : ∀ sign (j : Fin m), 0 < j.val → (G'.room sign j).domain = (G.room sign j).domain

set_option maxHeartbeats 800000 in
/-- Every angular geometry has thinner rooms at each larger buffer power and each continuous edge below the real ray.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–147,276–277`; `04-calculus.tex:46–77`. -/
theorem exists_thinnerRooms {P : FreePath F} (G : AngularGeometry P) {power : ℕ} (grows : G.bufferPower ≤ power)
    {edge : ℝ → ℝ} (edgeContinuous : Continuous edge) (below : ∀ u, G.commonStart < u → edge u < 0) :
    ∃ G' : AngularGeometry P, ThinnerRooms G G' power edge := by
  let speed : Fin m → ℝ → ℝ := fun j u => max (P.rate j u) (1 / G.constant)
  let w : Fin m → ℝ → ℝ := fun j u => 1 / (G.constant * speed j u * (max (1 + P.referenceLog j u) 1) ^ power)
  have began (sign : Bool) (j : Fin m) {u : ℝ} (late : G.commonStart < u) : (G.room sign j).start < u := by
    rw [G.common_start]; exact late
  have speedPos (j : Fin m) (u : ℝ) : 0 < speed j u :=
    (div_pos one_pos G.constant_positive).trans_le (le_max_right _ _)
  have denPos (j : Fin m) (u : ℝ) : 0 < G.constant * speed j u * (max (1 + P.referenceLog j u) 1) ^ power :=
    mul_pos (mul_pos G.constant_positive (speedPos j u)) (pow_pos (zero_lt_one.trans_le (le_max_right _ _)) _)
  have wPos (j : Fin m) (u : ℝ) : 0 < w j u := div_pos one_pos (denPos j u)
  have wContinuous (j : Fin m) : Continuous (w j) := by
    refine continuous_const.div ?_ fun u => (denPos j u).ne'
    exact (continuous_const.mul ((Hilbert16.FlagContours.rate_continuous P j).max continuous_const)).mul
      (((continuous_const.add (P.referenceLog_smooth j).continuous).max continuous_const).pow power)
  have wEq (sign : Bool) (j : Fin m) {u : ℝ} (late : G.commonStart < u) :
      w j u = 1 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ power) := by
    have log := G.reference_positive sign j j u (began sign j late)
    have rate := (G.real_rate_bounds sign j j u (began sign j late)).1
    have h₁ : speed j u = P.rate j u :=
      max_eq_left ((div_lt_div_of_pos_right log G.constant_positive).le.trans rate)
    have h₂ : max (1 + P.referenceLog j u) 1 = 1 + P.referenceLog j u := max_eq_left (by linarith)
    change 1 / (G.constant * speed j u * (max (1 + P.referenceLog j u) 1) ^ power) = _
    rw [h₁, h₂]
  have wLe (sign : Bool) (j : Fin m) {u : ℝ} (late : G.commonStart < u) : w j u ≤ (G.room sign j).sideWidth u := by
    have log := G.reference_positive sign j j u (began sign j late)
    have rate := G.rates_positive sign j u (began sign j late)
    rw [wEq sign j late]
    refine le_trans ?_ (G.side_width_lower sign j u (began sign j late))
    apply one_div_le_one_div_of_le (mul_pos (mul_pos G.constant_positive rate) (pow_pos (by linarith) _))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) grows) (mul_pos G.constant_positive rate).le
  let low (sign : Bool) (j : Fin m) (u : ℝ) : ℝ :=
    if j.val = 0 then max ((G.room sign j).lower u) (edge u) else (G.room sign j).lower u
  have lowContinuous (sign : Bool) (j : Fin m) : Continuous (low sign j) := by
    by_cases first : j.val = 0
    · simp only [low, first, ↓reduceIte]
      exact (G.room sign j).continuous_lower.max edgeContinuous
    · simp only [low, first, ↓reduceIte]
      exact (G.room sign j).continuous_lower
  have lowGe (sign : Bool) (j : Fin m) (u : ℝ) : (G.room sign j).lower u ≤ low sign j u := by
    dsimp only [low]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have positiveHeights (sign : Bool) (j : Fin m) {u : ℝ} (late : G.commonStart < u) :
      0 < (G.room sign j).good u - (G.room sign j).collarWidth u := by
    have := (G.room sign j).collar_small u (began sign j late)
    linarith [this.1, this.2]
  have lowLt (sign : Bool) (j : Fin m) {u : ℝ} (late : G.commonStart < u) :
      low sign j u < (G.room sign j).good u - (G.room sign j).collarWidth u := by
    have order := ((G.room sign j).ordered u (began sign j late)).1
    dsimp only [low]
    split_ifs
    · exact max_lt order ((below _ late).trans (positiveHeights sign j late))
    · exact order
  let room (sign : Bool) (j : Fin m) : BandRoom sign :=
    { G.room sign j with
      lower := low sign j
      upper := fun u => min ((G.room sign j).upper u) ((G.room sign j).side u + 2 * w j u)
      sideWidth := w j
      continuous_lower := lowContinuous sign j
      continuous_upper := (G.room sign j).continuous_upper.min
        ((G.room sign j).continuous_side.add (continuous_const.mul (wContinuous j)))
      side_positive := fun u _ => wPos j u
      ordered := fun u late => by
        have started : G.commonStart < u := (G.common_start sign j).symm.trans_lt late
        have order := (G.room sign j).ordered u late
        have width := wLe sign j started
        have pos := wPos j u
        exact ⟨lowLt sign j started, by linarith [order.2.1], lt_min (by linarith [order.2.2]) (by linarith)⟩ }
  have inside (sign : Bool) (j : Fin m) : (room sign j).domain ⊆ (G.room sign j).domain := fun z hz =>
    ⟨hz.1, (lowGe sign j z.re).trans_lt hz.2.1, hz.2.2.trans_le (min_le_left _ _)⟩
  have aboveCollar (sign : Bool) (j : Fin m) {u : ℝ} (late : G.commonStart < u) :
      (G.room sign j).good u - (G.room sign j).collarWidth u < (G.room sign j).side u + 2 * w j u := by
    have order := ((G.room sign j).ordered u (began sign j late)).2.1
    have collar := (G.room sign j).collar_positive u (began sign j late)
    have side := (G.room sign j).side_positive u (began sign j late)
    linarith [wPos j u]
  have enter (sign : Bool) (j : Fin m) (later : 0 < j.val) (u : ℝ) : low sign j u = (G.room sign j).lower u :=
    if_neg (by omega)
  -- a point of a later room under the good collar of that room stays in the thinner room
  have keeps (sign : Bool) (j : Fin m) (later : 0 < j.val) {z : ℂ} (here : z ∈ (G.room sign j).domain)
      (below : signedHeight sign z < (G.room sign j).good z.re - (G.room sign j).collarWidth z.re) :
      z ∈ (room sign j).domain := by
    have late : G.commonStart < z.re := (G.common_start sign j).symm.trans_lt here.1
    refine ⟨here.1, ?_, lt_min here.2.2 (below.trans (aboveCollar sign j late))⟩
    change low sign j z.re < _
    rw [enter sign j later]
    exact here.2.1
  obtain ⟨G', defining, rooms, start, det, weight, sidePower, angle, constant, error, jet, logs, buffer⟩ :=
    AngularGeometry.exists_withRooms_retainingSide G room power grows (fun sign j => G.common_start sign j) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) inside (fun sign j u late => wLe sign j late)
      (fun sign j u late => (wEq sign j late).ge)
      (fun sign j later u late => (enter sign j later u).trans (G.entering_boundary sign j later u late))
      (fun sign j later z hz => by
        let p : Fin m := ⟨j.val - 1, by omega⟩
        have old : z ∈ (G.room sign p).collar := ⟨inside sign p hz.1, hz.2⟩
        have late : G.commonStart < z.re := (G.common_start sign p).symm.trans_lt old.1.1
        have nest := G.contours_nested sign p (by dsimp only [p]; omega) z.re late
        have next : (⟨p.val + 1, by dsimp only [p]; omega⟩ : Fin m) = j := Fin.ext (by dsimp only [p]; omega)
        rw [next] at nest
        have order := ((G.room sign p).ordered z.re old.1.1).2.1
        have side := (G.room sign p).side_positive z.re old.1.1
        have height := (abs_lt.mp old.2).2
        exact keeps sign j later (G.entering_overlap sign j later old) (by linarith))
      (fun sign j last z hz => by
        have old : z ∈ (G.room sign j).fringe := ⟨inside sign j hz.1, hz.2⟩
        have late : G.commonStart < z.re := (G.common_start sign j).symm.trans_lt old.1.1
        have nest := G.contours_nested sign j last z.re late
        have side := (G.room sign j).side_positive z.re old.1.1
        have height := old.2.2
        exact keeps sign ⟨j.val + 1, last⟩ (Nat.succ_pos _) (G.fringe_overlap sign j last old) (by linarith))
      (fun j first sign u late => by
        have old := G.root_ray j first sign u (began sign j late)
        have zero : signedHeight sign (u : ℂ) = 0 := by simp [signedHeight]
        have low₀ := old.2.1
        have high₀ := old.2.2
        rw [zero, Complex.ofReal_re] at low₀ high₀
        refine ⟨old.1, ?_, ?_⟩
        · change low sign j (u : ℂ).re < _
          rw [zero, Complex.ofReal_re]
          dsimp only [low]
          rw [if_pos first]
          exact max_lt low₀ (below _ late)
        · change _ < min ((G.room sign j).upper (u : ℂ).re) ((G.room sign j).side (u : ℂ).re + 2 * w j (u : ℂ).re)
          rw [zero, Complex.ofReal_re]
          have side₀ := (positiveHeights sign j late).trans (aboveCollar sign j late)
          exact lt_min high₀ side₀)
      (fun j first sign u late => by
        have old := G.first_lower j first sign u late
        have := lowGe sign j u
        change -low sign j u ≤ (G.room (!sign) j).good u
        linarith)
  refine ⟨G', ⟨start, det, defining, weight, sidePower, angle, constant, error, jet, logs, buffer, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro sign j; rw [rooms]
  · intro sign j; rw [rooms]
  · intro sign j; rw [rooms]
  · intro sign j; rw [rooms]; exact inside sign j
  · intro sign j u late
    rw [start] at late
    rw [rooms, constant, buffer]
    refine ⟨min_le_right _ _, ?_⟩
    change w j u ≤ _
    rw [wEq sign j late]
    have log := G.reference_positive sign j j u (began sign j late)
    exact div_le_div_of_nonneg_right (by norm_num)
      (mul_pos (mul_pos G.constant_positive (G.rates_positive sign j u (began sign j late))) (pow_pos (by linarith) _)).le
  · intro sign j u _
    rw [rooms]
    exact lowGe sign j u
  · intro sign j first u
    rw [rooms]
    exact if_pos first

#print axioms exists_thinnerRooms

set_option maxHeartbeats 800000 in
/-- Every angular geometry has buffered rooms at each larger buffer power and each continuous edge below the real ray:
the side widths and the upper edges stay, the side widths still lie above the lower bound of the larger power, and only
the first rooms lose the part below the edge. Source: `02-flags.tex:581–634`; `03-separation.tex:91–147,276–277`;
`04-calculus.tex:46–77`. -/
theorem exists_bufferedRooms {P : FreePath F} (G : AngularGeometry P) {power : ℕ} (grows : G.bufferPower ≤ power)
    {edge : ℝ → ℝ} (edgeContinuous : Continuous edge) (below : ∀ u, G.commonStart < u → edge u < 0) :
    ∃ G' : AngularGeometry P, BufferedRooms G G' power edge := by
  have began (sign : Bool) (j : Fin m) {u : ℝ} (late : G.commonStart < u) : (G.room sign j).start < u := by
    rw [G.common_start]; exact late
  have widthLower (sign : Bool) (j : Fin m) {u : ℝ} (late : G.commonStart < u) :
      1 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ power) ≤ (G.room sign j).sideWidth u := by
    have log := G.reference_positive sign j j u (began sign j late)
    have rate := G.rates_positive sign j u (began sign j late)
    refine le_trans ?_ (G.side_width_lower sign j u (began sign j late))
    apply one_div_le_one_div_of_le (mul_pos (mul_pos G.constant_positive rate) (pow_pos (by linarith) _))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) grows) (mul_pos G.constant_positive rate).le
  let low (sign : Bool) (j : Fin m) (u : ℝ) : ℝ :=
    if j.val = 0 then max ((G.room sign j).lower u) (edge u) else (G.room sign j).lower u
  have lowContinuous (sign : Bool) (j : Fin m) : Continuous (low sign j) := by
    by_cases first : j.val = 0
    · simp only [low, first, ↓reduceIte]
      exact (G.room sign j).continuous_lower.max edgeContinuous
    · simp only [low, first, ↓reduceIte]
      exact (G.room sign j).continuous_lower
  have lowGe (sign : Bool) (j : Fin m) (u : ℝ) : (G.room sign j).lower u ≤ low sign j u := by
    dsimp only [low]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have positiveHeights (sign : Bool) (j : Fin m) {u : ℝ} (late : G.commonStart < u) :
      0 < (G.room sign j).good u - (G.room sign j).collarWidth u := by
    have := (G.room sign j).collar_small u (began sign j late)
    linarith [this.1, this.2]
  have lowLt (sign : Bool) (j : Fin m) {u : ℝ} (late : G.commonStart < u) :
      low sign j u < (G.room sign j).good u - (G.room sign j).collarWidth u := by
    have order := ((G.room sign j).ordered u (began sign j late)).1
    dsimp only [low]
    split_ifs
    · exact max_lt order ((below _ late).trans (positiveHeights sign j late))
    · exact order
  let room (sign : Bool) (j : Fin m) : BandRoom sign :=
    { G.room sign j with
      lower := low sign j
      continuous_lower := lowContinuous sign j
      ordered := fun u late => by
        have started : G.commonStart < u := (G.common_start sign j).symm.trans_lt late
        have order := (G.room sign j).ordered u late
        exact ⟨lowLt sign j started, order.2.1, order.2.2⟩ }
  have inside (sign : Bool) (j : Fin m) : (room sign j).domain ⊆ (G.room sign j).domain := fun z hz =>
    ⟨hz.1, (lowGe sign j z.re).trans_lt hz.2.1, hz.2.2⟩
  have enter (sign : Bool) (j : Fin m) (later : 0 < j.val) (u : ℝ) : low sign j u = (G.room sign j).lower u :=
    if_neg (by omega)
  have keeps (sign : Bool) (j : Fin m) (later : 0 < j.val) {z : ℂ} (here : z ∈ (G.room sign j).domain) :
      z ∈ (room sign j).domain := by
    refine ⟨here.1, ?_, here.2.2⟩
    change low sign j z.re < _
    rw [enter sign j later]
    exact here.2.1
  obtain ⟨G', defining, rooms, start, det, weight, sidePower, angle, constant, error, jet, logs, buffer⟩ :=
    AngularGeometry.exists_withRooms_retainingSide G room power grows (fun sign j => G.common_start sign j) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) inside (fun _ _ _ _ => le_rfl) (fun sign j u late => widthLower sign j late)
      (fun sign j later u late => (enter sign j later u).trans (G.entering_boundary sign j later u late))
      (fun sign j later z hz => by
        let p : Fin m := ⟨j.val - 1, by omega⟩
        have old : z ∈ (G.room sign p).collar := ⟨inside sign p hz.1, hz.2⟩
        exact keeps sign j later (G.entering_overlap sign j later old))
      (fun sign j last z hz => by
        have old : z ∈ (G.room sign j).fringe := ⟨inside sign j hz.1, hz.2⟩
        exact keeps sign ⟨j.val + 1, last⟩ (Nat.succ_pos _) (G.fringe_overlap sign j last old))
      (fun j first sign u late => by
        have old := G.root_ray j first sign u (began sign j late)
        have zero : signedHeight sign (u : ℂ) = 0 := by simp [signedHeight]
        have low₀ := old.2.1
        have high₀ := old.2.2
        rw [zero, Complex.ofReal_re] at low₀ high₀
        refine ⟨old.1, ?_, ?_⟩
        · change low sign j (u : ℂ).re < _
          rw [zero, Complex.ofReal_re]
          dsimp only [low]
          rw [if_pos first]
          exact max_lt low₀ (below _ late)
        · change _ < (G.room sign j).upper (u : ℂ).re
          rw [zero, Complex.ofReal_re]
          exact high₀)
      (fun j first sign u late => by
        have old := G.first_lower j first sign u late
        have := lowGe sign j u
        change -low sign j u ≤ (G.room (!sign) j).good u
        linarith)
  refine ⟨G', ⟨⟨start, det, defining, weight, sidePower, angle, constant, error, jet, logs, buffer, ?_, ?_, ?_, ?_, ?_,
    ?_⟩, ?_, ?_, ?_⟩⟩
  · intro sign j; rw [rooms]
  · intro sign j; rw [rooms]
  · intro sign j; rw [rooms]
  · intro sign j; rw [rooms]; exact inside sign j
  · intro sign j u _
    rw [rooms]
    exact lowGe sign j u
  · intro sign j first u
    rw [rooms]
    exact if_pos first
  · intro sign j; rw [rooms]
  · intro sign j; rw [rooms]
  · intro sign j later
    rw [rooms]
    exact Subset.antisymm (inside sign j) fun z hz => keeps sign j later hz

#print axioms ThinnerRooms.toSubRooms
#print axioms exists_bufferedRooms

end Hilbert16.CleanRoom
