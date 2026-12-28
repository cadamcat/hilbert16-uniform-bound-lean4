import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceEnvelope.Top.SourceGeometry
import Hilbert16.PackageProofs.SourceRatios.BandComparisons
/-!
# Owning band and adjacent scale comparisons

Source: 03-separation.tex:379–433,640–712.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

/-- Every earlier collar ends strictly before every later collar begins. -/
theorem collar_edges_separated {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : geometry.commonStart < u) {j l : Fin m} (hjl : j < l) :
    (geometry.room sign j).good u + (geometry.room sign j).collarWidth u <
      (geometry.room sign l).good u - (geometry.room sign l).collarWidth u := by
  let prev : Fin m := ⟨l.val - 1, by have := l.isLt; omega⟩
  have hprev : prev.val + 1 < m := by
    have := l.isLt
    change j.val < l.val at hjl
    dsimp only [prev]
    omega
  have hnext : (⟨prev.val + 1, hprev⟩ : Fin m) = l := by
    apply Fin.ext
    change j.val < l.val at hjl
    dsimp only [prev]
    omega
  have hnest := geometry.contours_nested sign prev hprev u hu
  rw [hnext] at hnest
  have hs : (geometry.room sign j).start < u := by rwa [geometry.common_start]
  have hp : (geometry.room sign prev).start < u := by rwa [geometry.common_start]
  have horder := ((geometry.room sign j).ordered u hs).2.1
  have hside := (geometry.room sign j).side_positive u hs
  have hprevside := (geometry.room sign prev).side_positive u hp
  have hle : j ≤ prev := by change j.val ≤ l.val - 1; change j.val < l.val at hjl; omega
  have hmono := (side_height_strictMono geometry sign hu).monotone hle
  linarith

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Collar edges increase with the band index. -/
theorem collar_edges_mono {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) {u : ℝ} (hu : geometry.commonStart < u)
    {t s : Fin m} (hts : t ≤ s) :
    (geometry.room sign t).good u + (geometry.room sign t).collarWidth u ≤
        (geometry.room sign s).good u + (geometry.room sign s).collarWidth u ∧
      (geometry.room sign t).good u - (geometry.room sign t).collarWidth u ≤
        (geometry.room sign s).good u - (geometry.room sign s).collarWidth u := by
  rcases eq_or_lt_of_le hts with rfl | hlt
  · exact ⟨le_rfl, le_rfl⟩
  · have hsep := collar_edges_separated geometry sign hu hlt
    have hcs := (geometry.room sign s).collar_positive u (by rw [geometry.common_start]; exact hu)
    have hct := (geometry.room sign t).collar_positive u (by rw [geometry.common_start]; exact hu)
    constructor <;> linarith

/-- At a point of its own band below that band's join, the actual coupled
rate differs from the band's own scale by at most an adjacent collar
difference. -/
theorem packet_rate_near_own_band {i : ι} {sign : Bool} {j l : Fin m} (hjp : j ≤ p)
    (hpl : p ≤ l) {z : ℂ}
    (hz : z ∈ coupledDomain (A.test i).geometry sign p)
    (hband : z ∈ ((A.test i).geometry.room sign j).domain)
    (hstop : j < p → signedHeight sign z <
      ((A.test i).geometry.room sign j).good z.re + ((A.test i).geometry.room sign j).collarWidth z.re)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hΔ : ∀ (j' : Fin m) (hj' : j' < p), z ∈ ((A.test i).geometry.room sign j').collar →
      ‖((A.test i).geometry.determination sign
          ⟨j'.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj') p.isLt⟩).scale l z -
        ((A.test i).geometry.determination sign j').scale l z‖ ≤ Δ) :
    ‖(G.packet i sign).rate l z - ((A.test i).geometry.determination sign j).scale l z‖ ≤ Δ := by
  set geometry := (A.test i).geometry with hgeom
  have hcommon : geometry.commonStart < z.re := by
    simpa only [geometry.common_start] using hband.1
  set h := signedHeight sign z with hh
  -- the lower edge of the band
  have hlower (hj0 : 0 < j.val) : (geometry.room sign ⟨j.val - 1, by omega⟩).good z.re -
      (geometry.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re < h := by
    have := geometry.entering_boundary sign j hj0 z.re hcommon
    rw [← this]; exact hband.2.1
  rcases (G.packet i sign).cover z hz with ⟨j', hj'p, hpiece⟩ | ⟨j', hj'p, hcol⟩
  · -- a pure piece: it is the own band
    have hjj : j' = j := by
      rcases lt_trichotomy j' j with hlt | heq | hgt
      · exfalso
        have hj0 : 0 < j.val := by have : j'.val < j.val := hlt; omega
        have hle : j' ≤ (⟨j.val - 1, by omega⟩ : Fin m) := by
          change j'.val ≤ j.val - 1; have : j'.val < j.val := hlt; omega
        have hmono := (collar_edges_mono geometry sign hcommon hle).2
        have htop := hpiece.2.2 (lt_of_lt_of_le hlt hjp)
        have := hlower hj0
        linarith
      · exact heq
      · exfalso
        have hj'0 : 0 < j'.val := by have : j.val < j'.val := hgt; omega
        have hle : j ≤ (⟨j'.val - 1, by omega⟩ : Fin m) := by
          change j.val ≤ j'.val - 1; have : j.val < j'.val := hgt; omega
        have hmono := (collar_edges_mono geometry sign hcommon hle).1
        have hbot := hpiece.2.1 hj'0
        have := hstop (lt_of_lt_of_le hgt hj'p)
        linarith
    subst hjj
    have hloc := (G.packet i sign).closed_rate_local j' hj'p l z hpl hpiece hz
    rw [hloc.eq_of_nhds, sub_self, norm_zero]
    exact hΔ0
  · -- a collar: the own band or the preceding one
    have hcolabs := abs_lt.mp hcol.2
    have hrate := (G.packet i sign).rate_interpolation j' hj'p l z hpl hcol hz
    obtain ⟨θ, hθ, hθeq⟩ := ((G.packet i sign).joinRule j' hj'p).real_range z hcol
    rw [← hθeq] at hrate
    have hdiff := hΔ j' hj'p hcol
    rcases lt_trichotomy j' j with hlt | heq | hgt
    · -- the preceding collar
      have hj0 : 0 < j.val := by have : j'.val < j.val := hlt; omega
      have hprev : (⟨j.val - 1, by omega⟩ : Fin m) = j' := by
        by_contra hne
        have hle : j' < (⟨j.val - 1, by omega⟩ : Fin m) := by
          rcases lt_or_gt_of_ne hne with h1 | h1
          · exfalso
            change j.val - 1 < j'.val at h1
            have : j'.val < j.val := hlt
            omega
          · exact h1
        have hsep := collar_edges_separated geometry sign hcommon hle
        have := hlower hj0
        linarith
      have hnext : (⟨j'.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj'p) p.isLt⟩ : Fin m) = j := by
        apply Fin.ext
        have := congrArg Fin.val hprev
        simp only at this ⊢
        omega
      rw [hrate]
      have heq' : (1 - (θ : ℂ)) * ((A.test i).geometry.determination sign j').scale l z +
          (θ : ℂ) * ((A.test i).geometry.determination sign
            ⟨j'.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj'p) p.isLt⟩).scale l z -
          ((A.test i).geometry.determination sign j).scale l z =
          (1 - (θ : ℂ)) * (((A.test i).geometry.determination sign j').scale l z -
            ((A.test i).geometry.determination sign
              ⟨j'.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj'p) p.isLt⟩).scale l z) := by
        rw [hnext]; ring
      rw [heq', norm_mul]
      have hdiff' : ‖((A.test i).geometry.determination sign j').scale l z -
          ((A.test i).geometry.determination sign
            ⟨j'.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj'p) p.isLt⟩).scale l z‖ ≤ Δ := by
        rw [norm_sub_rev]; exact hdiff
      have hn : ‖1 - (θ : ℂ)‖ ≤ 1 := by
        rw [show (1 : ℂ) - (θ : ℂ) = ((1 - θ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by linarith [hθ.2])]
        linarith [hθ.1]
      calc ‖1 - (θ : ℂ)‖ * _ ≤ 1 * Δ :=
            mul_le_mul hn hdiff' (norm_nonneg _) zero_le_one
        _ = Δ := one_mul Δ
    · -- the own collar
      subst heq
      rw [hrate]
      have heq' : (1 - (θ : ℂ)) * ((A.test i).geometry.determination sign j').scale l z +
          (θ : ℂ) * ((A.test i).geometry.determination sign
            ⟨j'.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj'p) p.isLt⟩).scale l z -
          ((A.test i).geometry.determination sign j').scale l z =
          (θ : ℂ) * (((A.test i).geometry.determination sign
            ⟨j'.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj'p) p.isLt⟩).scale l z -
              ((A.test i).geometry.determination sign j').scale l z) := by ring
      rw [heq', norm_mul]
      have hn : ‖(θ : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθ.1]; exact hθ.2
      calc ‖(θ : ℂ)‖ * _ ≤ 1 * Δ := mul_le_mul hn hdiff (norm_nonneg _) zero_le_one
        _ = Δ := one_mul Δ
    · exfalso
      have hsep := collar_edges_separated geometry sign hcommon hgt
      have := hstop (lt_trans hgt hj'p)
      linarith

/-- On a join collar the adjacent later scales agree up to one unit once the
join cost dominates a fixed multiple of the outer logarithm; only packet
readiness at the point is used. -/
theorem exists_adjacent_later_scale_unit (G : CoupledFamily A E p ell) :
    ∃ D : ℝ, 0 < D ∧ ∀ i sign (t : Fin m) (htp : t < p) (l : Fin m), p ≤ l → ∀ z,
      z ∈ ((A.test i).geometry.room sign t).collar →
      G.bounds.threshold.Ready (A.test i).path z.re →
      Antitone (fun l => (A.test i).path.referenceLog l z.re) →
      (A.test i).geometry.error.value z.re ≤ 1 →
      D * (A.test i).path.referenceLog p z.re + |Real.log G.bounds.constant| ≤
        G.bounds.joinPrecision * (A.test i).path.joinCost t z.re →
      ‖((A.test i).geometry.determination sign
          ⟨t.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt htp) p.isLt⟩).scale l z -
        ((A.test i).geometry.determination sign t).scale l z‖ ≤ 1 := by
  obtain ⟨D, hD, hmultiplier⟩ := exists_band_difference_multiplier F
  refine ⟨D, hD, ?_⟩
  intro i sign t htp l hpl z hz hready horder herr hjoin
  have hjnext : t.val + 1 < m := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt htp) p.isLt
  let next : Fin m := ⟨t.val + 1, hjnext⟩
  have hnext : 0 < next.val := by dsimp only [next]; omega
  have hprev : (⟨next.val - 1, by omega⟩ : Fin m) = t := by
    apply Fin.ext
    dsimp only [next]
    omega
  have hz' : z ∈ ((A.test i).geometry.room sign next).domain := by
    apply (A.test i).geometry.entering_overlap sign next hnext
    simpa only [hprev] using hz
  have hnextp : next ≤ p := Nat.succ_le_of_lt htp
  set K := G.bounds.constant * Real.exp (-G.bounds.joinPrecision * (A.test i).path.joinCost t z.re)
    with hK
  have hbackground (l' : Fin m) (_hl : p ≤ l') :
      ‖((A.test i).geometry.determination sign t).background z l' -
        ((A.test i).geometry.determination sign next).background z l'‖ ≤ K := by
    have h := G.bounds.background_join i sign t hjnext l' z hz hready
    rw [(E i).background_identity sign t l' z hz.1,
      (E i).background_identity sign next l' z hz'] at h
    exact h
  obtain ⟨_, hscale⟩ := hmultiplier (A.test i).path (A.test i).geometry sign sign t next p p l z
    K hz.1 hz' htp.le hnextp (by omega) hpl horder herr
    (mul_nonneg G.bounds.constant_positive.le (Real.exp_pos _).le) hbackground
  have h := hscale hpl
  rw [norm_sub_rev] at h
  have hK0 := G.bounds.constant_positive
  calc _ ≤ Real.exp (D * (A.test i).path.referenceLog p z.re) * K := h
    _ = G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
          G.bounds.joinPrecision * (A.test i).path.joinCost t z.re) := by
        rw [hK, sub_eq_add_neg, Real.exp_add, neg_mul]; ring
    _ ≤ G.bounds.constant * Real.exp (-Real.log G.bounds.constant) := by
        apply mul_le_mul_of_nonneg_left _ hK0.le
        apply Real.exp_le_exp.mpr
        linarith [neg_abs_le (Real.log G.bounds.constant), le_abs_self (Real.log G.bounds.constant)]
    _ = 1 := by rw [Real.exp_neg, Real.exp_log hK0]; field_simp

end Hilbert16.PackageProofs.SourceRatios
