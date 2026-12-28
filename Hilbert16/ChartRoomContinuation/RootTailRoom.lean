import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryWithRooms
/-! # Retaining a sample in a root room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply Filter

private def tailLower (lower target : ℝ → ℝ) (U u : ℝ) : ℝ :=
  max (lower u) (min (target u) (lower u + max 0 (u - U) * |target u - lower u|))

private theorem tailLower_eq_before (lower target : ℝ → ℝ) {U u : ℝ} (hu : u ≤ U) :
    tailLower lower target U u = lower u := by
  simp only [tailLower, max_eq_left (sub_nonpos.mpr hu), zero_mul, add_zero]
  exact max_eq_left (min_le_right _ _)

private theorem tailLower_eq_after (lower target : ℝ → ℝ) {U u : ℝ} (hu : U + 1 ≤ u) :
    tailLower lower target U u = max (lower u) (target u) := by
  by_cases h : lower u ≤ target u
  · have one_le : 1 ≤ max 0 (u - U) := (by linarith : 1 ≤ u - U).trans (le_max_right _ _)
    have diff_le := (le_abs_self (target u - lower u)).trans
      (by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right one_le (abs_nonneg (target u - lower u)))
    unfold tailLower
    rw [min_eq_left (by linarith)]
  · have h' := (lt_of_not_ge h).le
    exact (max_eq_left ((min_le_left _ _).trans h')).trans (max_eq_left h').symm

private theorem tailLower_neg (lower target : ℝ → ℝ) {U u : ℝ} (hl : lower u < 0)
    (ht : U < u → target u < 0) : tailLower lower target U u < 0 := by
  by_cases hu : u ≤ U
  · simpa only [tailLower_eq_before lower target hu] using hl
  · exact max_lt hl ((min_le_left _ _).trans_lt (ht (lt_of_not_ge hu)))

private def rootRoomWithTailLower {sign : Bool} (B : BandRoom sign) (target : ℝ → ℝ) (U : ℝ)
    (continuous_target : Continuous target) (negative : ∀ u, B.start < u → B.lower u < 0)
    (target_negative : ∀ u, U < u → target u < 0) : BandRoom sign :=
  { B with
    lower := tailLower B.lower target U
    continuous_lower := B.continuous_lower.max (continuous_target.min
      (B.continuous_lower.add ((continuous_const.max (continuous_id.sub continuous_const)).mul
        (continuous_target.sub B.continuous_lower).abs)))
    ordered := fun u hu => by
      have neg := tailLower_neg B.lower target (negative u hu) (target_negative u)
      have collar := B.collar_small u hu
      exact ⟨neg.trans (by linarith [collar.1, collar.2]), (B.ordered u hu).2⟩ }

/-- Root rooms can be narrowed towards any later geometry with the same
root sides. Both geometries retain the real ray, and the original rooms
remain available through the selected column.
Source: `03-separation.tex:91–118,276–277` and `04-calculus.tex:46–77,108–122`. -/
theorem _root_.Hilbert16.Blueprint.AngularGeometry.exists_rootTailGeometry_towards
    {m k : ℕ} {F : FlagSignature m k} {p q : FreePath F}
    (G : AngularGeometry p) (H : AngularGeometry q)
    (firstBand : Fin m) (firstZero : firstBand.val = 0)
    (sampleColumn floor : ℝ) (start : H.commonStart ≤ floor)
    (sameSide : ∀ sign u, floor < u → (G.room sign firstBand).start < u →
      (H.room sign firstBand).side u = (G.room sign firstBand).side u) :
    ∃ G' : AngularGeometry p, ∃ U : ℝ,
      G'.commonStart = G.commonStart ∧ G'.determination = G.determination ∧
      G'.sideWeight = G.sideWeight ∧ G'.sidePower = G.sidePower ∧ G'.epsilon = G.epsilon ∧
      G'.constant = G.constant ∧ G'.error = G.error ∧ G'.jetOrder = G.jetOrder ∧
      G'.polylogPower = G.polylogPower ∧ G'.bufferPower = G.bufferPower ∧
      sampleColumn ≤ U ∧
      (∀ sign j, (G'.room sign j).good = (G.room sign j).good ∧
        (G'.room sign j).side = (G.room sign j).side ∧
        (G'.room sign j).collarWidth = (G.room sign j).collarWidth ∧
        (G'.room sign j).sideWidth = (G.room sign j).sideWidth ∧
        (G'.room sign j).upper = (G.room sign j).upper ∧
        (∀ u, (G.room sign j).lower u ≤ (G'.room sign j).lower u) ∧
        (G'.room sign j).domain ⊆ (G.room sign j).domain) ∧
      (∀ sign j z, z.re ≤ U → z ∈ (G.room sign j).domain → z ∈ (G'.room sign j).domain) ∧
      (∀ sign (j : Fin m), 0 < j.val → G'.room sign j = G.room sign j) ∧
      ∀ sign z, U + 1 ≤ z.re → z ∈ (G'.room sign firstBand).belowSide →
        z ∈ (H.room sign firstBand).belowSide := by
  let U := max sampleColumn floor
  have sample_le : sampleColumn ≤ U := le_max_left _ _
  have responseRay (sign : Bool) (u : ℝ) (hu : U < u) :
      (u : ℂ) ∈ (H.room sign firstBand).domain :=
    H.root_ray firstBand firstZero sign u
      ((H.common_start sign firstBand).trans_le (start.trans (le_max_right _ _)) |>.trans_lt hu)
  have oldNeg (sign : Bool) (u : ℝ) (hu : (G.room sign firstBand).start < u) :
      (G.room sign firstBand).lower u < 0 := by
    have ray := G.root_ray firstBand firstZero sign u hu
    simpa only [signedHeight, Complex.ofReal_im, Complex.ofReal_re, mul_zero] using ray.2.1
  have newNeg (sign : Bool) (u : ℝ) (hu : U < u) :
      (H.room sign firstBand).lower u < 0 := by
    have ray := responseRay sign u hu
    simpa only [signedHeight, Complex.ofReal_im, Complex.ofReal_re, mul_zero] using ray.2.1
  let root (sign : Bool) :=
    rootRoomWithTailLower (G.room sign firstBand) (H.room sign firstBand).lower U
      (H.room sign firstBand).continuous_lower (oldNeg sign) (newNeg sign)
  let rooms (sign : Bool) (j : Fin m) :=
    if j = firstBand then root sign else G.room sign j
  have later_room (sign : Bool) (j : Fin m) (hj : 0 < j.val) :
      rooms sign j = G.room sign j := by
    have neq : j ≠ firstBand := by
      intro eq
      rw [eq, firstZero] at hj
      exact (lt_irrefl _ hj)
    exact ite_eq_right neq
  have views (sign : Bool) (j : Fin m) :
      (rooms sign j).start = (G.room sign j).start ∧
      (rooms sign j).good = (G.room sign j).good ∧
      (rooms sign j).side = (G.room sign j).side ∧
      (rooms sign j).upper = (G.room sign j).upper ∧
      (rooms sign j).collarWidth = (G.room sign j).collarWidth ∧
      (rooms sign j).sideWidth = (G.room sign j).sideWidth := by
    by_cases hj : j = firstBand
    · subst j
      simp only [rooms, ite_eq_left rfl, root, rootRoomWithTailLower, and_self]
    · simp [rooms, hj]
  have lower_le (sign : Bool) (j : Fin m) (u : ℝ) :
      (G.room sign j).lower u ≤ (rooms sign j).lower u := by
    by_cases hj : j = firstBand
    · subst j
      simp only [rooms, ite_eq_left rfl, root, rootRoomWithTailLower, tailLower]
      exact le_max_left _ _
    · simp [rooms, hj]
  have sub (sign : Bool) (j : Fin m) : (rooms sign j).domain ⊆ (G.room sign j).domain := by
    intro z hz
    obtain ⟨hs, hl, hu⟩ := hz
    rw [(views sign j).1] at hs
    rw [(views sign j).2.2.2.1] at hu
    exact ⟨hs, (lower_le sign j z.re).trans_lt hl, hu⟩
  have enter (sign : Bool) (j : Fin m) (hj : 0 < j.val) :
      (rooms sign ⟨j.val - 1, by omega⟩).collar ⊆ (rooms sign j).domain := by
    intro z hz
    rw [later_room sign j hj]
    let p : Fin m := ⟨j.val - 1, by omega⟩
    have oldCollar : z ∈ (G.room sign p).collar := by
      refine ⟨sub sign p hz.1, ?_⟩
      have h := hz.2
      change |signedHeight sign z - (rooms sign p).good z.re| < (rooms sign p).collarWidth z.re at h
      rw [(views sign p).2.1, (views sign p).2.2.2.2.1] at h
      exact h
    exact G.entering_overlap sign j hj oldCollar
  have fringe (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) :
      (rooms sign j).fringe ⊆ (rooms sign ⟨j.val + 1, hj⟩).domain := by
    intro z hz
    rw [later_room sign ⟨j.val + 1, hj⟩ (Nat.zero_lt_succ _)]
    have oldFringe : z ∈ (G.room sign j).fringe := by
      refine ⟨sub sign j hz.1, ?_, ?_⟩
      · have h := hz.2.1
        change (rooms sign j).good z.re - (rooms sign j).collarWidth z.re < signedHeight sign z at h
        rw [(views sign j).2.1, (views sign j).2.2.2.2.1] at h
        exact h
      · have h := hz.2.2
        change signedHeight sign z ≤ (rooms sign j).side z.re at h
        rw [(views sign j).2.2.1] at h
        exact h
    exact G.fringe_overlap sign j hj oldFringe
  obtain ⟨G', hroom, hstart, hdet, hweight, hpower, heps, hconst, herr, hjets, hlog, hbuffer⟩ :=
    AngularGeometry.exists_withRooms G rooms G.bufferPower le_rfl
      (fun sign j => (views sign j).1.trans (G.common_start sign j))
      (fun sign j => (views sign j).2.1) (fun sign j => (views sign j).2.2.1)
      (fun sign j => (views sign j).2.2.2.2.1) sub
      (fun sign j u _ => le_of_eq (congrFun (views sign j).2.2.2.2.2 u))
      (fun sign j u hu => by
        rw [(views sign j).2.2.2.2.2]
        exact G.side_width_lower sign j u ((G.common_start sign j).symm ▸ hu))
      (by
        intro sign j hj u hu
        rw [later_room sign j hj, (views sign _).2.1, (views sign _).2.2.2.2.1]
        exact G.entering_boundary sign j hj u hu)
      enter fringe
      (by
        intro j hj sign u hu
        have eq : j = firstBand := Fin.ext (hj.trans firstZero.symm)
        subst j
        have before : (G.room sign firstBand).start < u := (G.common_start sign _).symm ▸ hu
        have ray := G.root_ray firstBand hj sign u before
        simp only [rooms, ite_eq_left rfl]
        refine ⟨ray.1, ?_, ray.2.2⟩
        change tailLower (G.room sign firstBand).lower (H.room sign firstBand).lower U (u : ℂ).re <
          signedHeight sign (u : ℂ)
        simpa only [signedHeight, Complex.ofReal_im, Complex.ofReal_re, mul_zero] using
          tailLower_neg (G.room sign firstBand).lower (H.room sign firstBand).lower
            (oldNeg sign u before) (newNeg sign u))
      (fun j hj sign u hu => by
        rw [(views (!sign) j).2.1]
        exact (neg_le_neg (lower_le sign j u)).trans (G.first_lower j hj sign u hu))
  refine ⟨G', U, hstart, hdet, hweight, hpower, heps, hconst, herr, hjets, hlog, hbuffer,
    sample_le, ?_, ?_, ?_, ?_⟩
  · rw [hroom]
    intro sign j
    obtain ⟨_, good, side, upper, collar, width⟩ := views sign j
    exact ⟨good, side, collar, width, upper, lower_le sign j, sub sign j⟩
  · rw [hroom]
    intro sign j z early hz
    by_cases hj : j = firstBand
    · subst j
      simp only [rooms, ite_eq_left rfl]
      refine ⟨hz.1, ?_, hz.2.2⟩
      change tailLower (G.room sign firstBand).lower (H.room sign firstBand).lower U z.re <
        signedHeight sign z
      rw [tailLower_eq_before _ _ early]
      exact hz.2.1
    · simpa only [rooms, ite_eq_right hj] using hz
  · rw [hroom]
    exact later_room
  · rw [hroom]
    intro sign z late hz
    have afterU : U < z.re := by linarith
    have realPoint := responseRay sign z.re afterU
    let j := firstBand
    have after : (H.room sign j).start < z.re := by
      simpa only [Complex.ofReal_re] using realPoint.1
    have before : (G.room sign j).start < z.re := by
      simpa only [rooms, ite_eq_left rfl, root, rootRoomWithTailLower] using hz.1.1
    have side := sameSide sign z.re ((le_max_right _ _).trans_lt afterU) before
    have below : signedHeight sign z ≤ (H.room sign j).side z.re := by
      rw [side]
      simpa only [rooms, ite_eq_left rfl, root, rootRoomWithTailLower] using hz.2
    have upper : (H.room sign j).side z.re < (H.room sign j).upper z.re :=
      (lt_add_of_pos_right _ ((H.room sign j).side_positive z.re after)).trans
        ((H.room sign j).ordered z.re after).2.2
    have lower := hz.1.2.1
    change (rooms sign firstBand).lower z.re < signedHeight sign z at lower
    simp only [rooms, ite_eq_left rfl, root, rootRoomWithTailLower, tailLower_eq_after _ _ late] at lower
    exact ⟨⟨after, (le_max_right _ _).trans_lt lower, below.trans_lt upper⟩, below⟩

/-- The two root rooms can be restricted past a prescribed column
so that their tails below the retained sides lie in the narrowed response. The
restriction keeps the real ray, the original contours, all higher rooms, and all room points up
through the prescribed column. Source: `03-separation.tex:91–118,276–277`,
`04-calculus.tex:46–77,108–122`. -/
theorem FlagPacketResponse.exists_rootTailGeometry_all
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} (O : FlagPacketResponse A seed)
    (i : ι) (sampleColumn : ℝ) :
    let G := (A.test i).geometry
    ∃ G' : AngularGeometry (A.test i).path, ∃ U : ℝ,
      G'.commonStart = G.commonStart ∧ G'.determination = G.determination ∧
      G'.sideWeight = G.sideWeight ∧ G'.sidePower = G.sidePower ∧ G'.epsilon = G.epsilon ∧
      G'.constant = G.constant ∧ G'.error = G.error ∧ G'.jetOrder = G.jetOrder ∧
      G'.polylogPower = G.polylogPower ∧ G'.bufferPower = G.bufferPower ∧
      sampleColumn ≤ U ∧
      (∀ sign j, (G'.room sign j).good = (G.room sign j).good ∧
        (G'.room sign j).side = (G.room sign j).side ∧
        (G'.room sign j).collarWidth = (G.room sign j).collarWidth ∧
        (G'.room sign j).sideWidth = (G.room sign j).sideWidth ∧
        (G'.room sign j).upper = (G.room sign j).upper ∧
        (∀ u, (G.room sign j).lower u ≤ (G'.room sign j).lower u) ∧
        (G'.room sign j).domain ⊆ (G.room sign j).domain) ∧
      (∀ sign j z, z.re ≤ U → z ∈ (G.room sign j).domain → z ∈ (G'.room sign j).domain) ∧
      (∀ sign (j : Fin m), 0 < j.val → G'.room sign j = G.room sign j) ∧
      ∀ sign z, U + 1 ≤ z.re → z ∈ (G'.room sign C.firstBand).belowSide →
        z ∈ ((O.family.test i).geometry.room sign C.firstBand).belowSide := by
  exact (A.test i).geometry.exists_rootTailGeometry_towards (O.family.test i).geometry
    C.firstBand C.firstBand_zero sampleColumn (O.family.test i).geometry.commonStart le_rfl
    (fun sign u hu old => (O.contours i sign C.firstBand u
      (((O.family.test i).geometry.common_start sign C.firstBand).symm ▸ hu) old).2)

/-- For one scale, the two root rooms can be restricted past a prescribed column
so that their tails below the retained sides lie in the narrowed response. The
restriction keeps the real ray, the original contours and all room points up
through the prescribed column. Source: `03-separation.tex:91–118,276–277`,
`04-calculus.tex:46–77,108–122`. -/
theorem FlagPacketResponse.exists_rootTailGeometry
    {Tag : Type} {n k : ℕ} {F : FlagSignature 1 k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest 1 n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} (O : FlagPacketResponse A seed)
    (i : ι) (sampleColumn : ℝ) :
    let G := (A.test i).geometry
    ∃ G' : AngularGeometry (A.test i).path, ∃ U : ℝ,
      G'.commonStart = G.commonStart ∧ G'.determination = G.determination ∧
      G'.sideWeight = G.sideWeight ∧ G'.sidePower = G.sidePower ∧ G'.epsilon = G.epsilon ∧
      G'.constant = G.constant ∧ G'.error = G.error ∧ G'.jetOrder = G.jetOrder ∧
      G'.polylogPower = G.polylogPower ∧ G'.bufferPower = G.bufferPower ∧
      sampleColumn ≤ U ∧
      (∀ sign j, (G'.room sign j).good = (G.room sign j).good ∧
        (G'.room sign j).side = (G.room sign j).side ∧
        (G'.room sign j).collarWidth = (G.room sign j).collarWidth ∧
        (G'.room sign j).sideWidth = (G.room sign j).sideWidth ∧
        (G'.room sign j).upper = (G.room sign j).upper ∧
        (∀ u, (G.room sign j).lower u ≤ (G'.room sign j).lower u) ∧
        (G'.room sign j).domain ⊆ (G.room sign j).domain) ∧
      (∀ sign j z, z.re ≤ U → z ∈ (G.room sign j).domain → z ∈ (G'.room sign j).domain) ∧
      ∀ sign z, U + 1 ≤ z.re → z ∈ (G'.room sign C.firstBand).belowSide →
        z ∈ ((O.family.test i).geometry.room sign C.firstBand).belowSide := by
  obtain ⟨G, U, start, det, weight, power, angles, constant, error, order, logPower, buffer,
    sample, rooms, early, _, tail⟩ := FlagPacketResponse.exists_rootTailGeometry_all O i sampleColumn
  exact ⟨G, U, start, det, weight, power, angles, constant, error, order, logPower, buffer,
    sample, rooms, early, tail⟩

#print axioms AngularGeometry.exists_rootTailGeometry_towards
#print axioms FlagPacketResponse.exists_rootTailGeometry_all
#print axioms FlagPacketResponse.exists_rootTailGeometry

end Hilbert16.OneRateLayers
