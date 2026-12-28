import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Pending.RootCoupledGrowth
/-!
Near its own band, the coupled function is the band formula up to the
selected join error. Source: 03-separation.tex:270–294.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

private theorem coupledValue_side_height_strictMono {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : geometry.commonStart < u) :
    StrictMono (fun j => (geometry.room sign j).side u) := by
  cases m with
  | zero => exact fun i => Fin.elim0 i
  | succ m =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    have hj : (geometry.room sign j.castSucc).start < u := by
      rw [geometry.common_start]
      exact hu
    have hn : (geometry.room sign j.succ).start < u := by
      rw [geometry.common_start]
      exact hu
    have hnest := geometry.contours_nested sign j.castSucc (Nat.succ_lt_succ j.isLt) u hu
    have hside := (geometry.room sign j.castSucc).side_positive u hj
    have hnextside := (geometry.room sign j.succ).side_positive u hn
    have hnextcollar := (geometry.room sign j.succ).collar_positive u hn
    have hnext := ((geometry.room sign j.succ).ordered u hn).2.1
    change (geometry.room sign j.castSucc).side u +
      (geometry.room sign j.castSucc).sideWidth u <
        (geometry.room sign j.succ).good u -
          (geometry.room sign j.succ).collarWidth u at hnest
    linarith

private theorem coupledValue_collar_edges_separated {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) {u : ℝ}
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
  have hs : (geometry.room sign j).start < u := by
    rw [geometry.common_start]
    exact hu
  have hp : (geometry.room sign prev).start < u := by
    rw [geometry.common_start]
    exact hu
  have horder := ((geometry.room sign j).ordered u hs).2.1
  have hside := (geometry.room sign j).side_positive u hs
  have hprevside := (geometry.room sign prev).side_positive u hp
  have hle : j ≤ prev := by
    change j.val ≤ l.val - 1
    change j.val < l.val at hjl
    omega
  have hmono := (coupledValue_side_height_strictMono geometry sign hu).monotone hle
  linarith

private theorem coupledValue_collar_edges_mono {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : geometry.commonStart < u) {t s : Fin m} (hts : t ≤ s) :
    (geometry.room sign t).good u + (geometry.room sign t).collarWidth u ≤
        (geometry.room sign s).good u + (geometry.room sign s).collarWidth u ∧
      (geometry.room sign t).good u - (geometry.room sign t).collarWidth u ≤
        (geometry.room sign s).good u - (geometry.room sign s).collarWidth u := by
  rcases eq_or_lt_of_le hts with rfl | hlt
  · exact ⟨le_rfl, le_rfl⟩
  · have hsep := coupledValue_collar_edges_separated geometry sign hu hlt
    have hcs := (geometry.room sign s).collar_positive u (by rw [geometry.common_start]; exact hu)
    have hct := (geometry.room sign t).collar_positive u (by rw [geometry.common_start]; exact hu)
    constructor <;> linarith

private theorem coupledValue_norm_interpolation_sub_right_le (a b : ℂ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ‖(1 - (θ : ℂ)) * a + (θ : ℂ) * b - b‖ ≤ ‖a - b‖ := by
  have heq : (1 - (θ : ℂ)) * a + (θ : ℂ) * b - b = (1 - (θ : ℂ)) * (a - b) := by ring
  have hnorm : ‖(1 : ℂ) - (θ : ℂ)‖ = 1 - θ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr hθ.2)]
  rw [heq, norm_mul, hnorm]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hθ.1])

private theorem coupledValue_norm_affine_interpolation_sub_le {a b t : ℂ} {θ M : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (ha : ‖a - t‖ ≤ M) (hb : ‖b - t‖ ≤ M) :
    ‖(1 - (θ : ℂ)) * a + (θ : ℂ) * b - t‖ ≤ M := by
  have heq : (1 - (θ : ℂ)) * a + (θ : ℂ) * b - t =
      (1 - (θ : ℂ)) * (a - t) + (θ : ℂ) * (b - t) := by ring
  have hleft : ‖1 - (θ : ℂ)‖ = 1 - θ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr hθ.2)]
  rw [heq]
  calc
    _ ≤ ‖(1 - (θ : ℂ)) * (a - t)‖ + ‖(θ : ℂ) * (b - t)‖ := norm_add_le _ _
    _ = (1 - θ) * ‖a - t‖ + θ * ‖b - t‖ := by
      rw [norm_mul, norm_mul, hleft, Complex.norm_of_nonneg hθ.1]
    _ ≤ (1 - θ) * M + θ * M := add_le_add
      (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ.2))
      (mul_le_mul_of_nonneg_left hb hθ.1)
    _ = M := by ring

/- Proof sketch. Write `P_l` for `((G.packet i sign).piece l _).jet []` and
`geom := (A.test i).geometry`; `room sign j` has lower edge
`good_{j-1} - collar_{j-1}` past the common start (`entering_boundary`).
Case 1, `0 < j.val` and `z ∈ (geom.room sign (j-1)).collar`: by `interpolation`
at `j - 1`, `value z - P_j z = (1 - χ) (P_{j-1} z - P_j z)` with `χ` real in
`[0,1]` (`real_range`), so the norm is at most `joinConstant * exp (-joinPrecision * joinCost)`
by `join_error`, which is at most `G.commonBound` (`join_constant`; `joinCost ≥ 0`
from `rates_positive`). Case 2, `j < p` and `z ∈ (geom.room sign j).collar`: the same
with `value z - P_j z = χ (P_{j+1} z - P_j z)`. Otherwise `z` lies in
`coupledClosedInterior geom sign j p` (heights between the two collars, closed),
and `closed_interior_local` gives `value z = P_j z`. -/
/-- Near its own band the coupled function is the band formula up to the join
error. -/
theorem coupled_value_near_band (G : CoupledFamily A E p ell) (i : ι) (sign : Bool)
    (j : Fin m) (hj : j ≤ p) {z : ℂ}
    (hz : z ∈ coupledDomain (A.test i).geometry sign p)
    (hroom : z ∈ ((A.test i).geometry.room sign j).domain)
    (hstart : (A.test i).geometry.commonStart < z.re)
    (htop : j < p → signedHeight sign z <
      ((A.test i).geometry.room sign j).good z.re +
        ((A.test i).geometry.room sign j).collarWidth z.re)
    (hwin : (A.test i).InWindow G.bounds.threshold z.re) :
    ‖(G.packet i sign).value z - ((G.packet i sign).piece j hj).jet [] z‖ ≤
      G.commonBound := by
  have hcommon : (A.test i).geometry.commonStart < z.re := hstart
  have hlower (hj0 : 0 < j.val) :
      ((A.test i).geometry.room sign ⟨j.val - 1, by omega⟩).good z.re -
        ((A.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re <
          signedHeight sign z := by
    have henter := (A.test i).geometry.entering_boundary sign j hj0 z.re hcommon
    rw [← henter]
    exact hroom.2.1
  have hjoin_bound (t : Fin m) (ht : t < p)
      (hcollar : z ∈ ((A.test i).geometry.room sign t).collar) :
      (G.packet i sign).joinConstant * Real.exp
          (-(G.packet i sign).joinPrecision * (A.test i).path.joinCost t z.re) ≤
        G.commonBound := by
    have hrate := (A.test i).geometry.rates_positive sign t z.re
      (by rw [(A.test i).geometry.common_start]; exact hcommon)
    have hcost : 0 ≤ (A.test i).path.joinCost t z.re :=
      div_nonneg (Real.exp_pos _).le hrate.le
    have hexp : Real.exp
        (-(G.packet i sign).joinPrecision * (A.test i).path.joinCost t z.re) ≤ 1 := by
      have hrewrite : -(G.packet i sign).joinPrecision *
          (A.test i).path.joinCost t z.re =
            -((G.packet i sign).joinPrecision * (A.test i).path.joinCost t z.re) := by ring
      rw [hrewrite]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (G.packet i sign).joinPrecision_positive.le hcost))
    calc
      _ ≤ (G.packet i sign).joinConstant * 1 :=
        mul_le_mul_of_nonneg_left hexp (G.packet i sign).joinConstant_positive.le
      _ = (G.packet i sign).joinConstant := mul_one _
      _ ≤ G.commonBound := G.join_constant i sign
  rcases (G.packet i sign).cover z hz with hpiece | hcollar
  · obtain ⟨j', hj'p, hclosed⟩ := hpiece
    have hj'j : j' = j := by
      rcases lt_trichotomy j' j with hlt | heq | hgt
      · exfalso
        have hj0 : 0 < j.val := by have : j'.val < j.val := hlt; omega
        let prev : Fin m := ⟨j.val - 1, by omega⟩
        have hle : j' ≤ prev := by
          change j'.val ≤ j.val - 1
          have : j'.val < j.val := hlt
          omega
        have hmono := coupledValue_collar_edges_mono (A.test i).geometry sign hcommon hle
        have htop' := hclosed.2.2 (lt_of_lt_of_le hlt hj)
        have hbottom := hlower hj0
        linarith
      · exact heq
      · exfalso
        have hj'0 : 0 < j'.val := by have : j.val < j'.val := hgt; omega
        let prev : Fin m := ⟨j'.val - 1, by omega⟩
        have hle : j ≤ prev := by
          change j.val ≤ j'.val - 1
          have : j.val < j'.val := hgt
          omega
        have hmono := coupledValue_collar_edges_mono (A.test i).geometry sign hcommon hle
        have hbottom := hclosed.2.1 hj'0
        have htop' := htop (lt_of_lt_of_le hgt hj'p)
        linarith
    subst j'
    have hlocal := (G.packet i sign).closed_interior_local j hj z hclosed hz
    rw [(hlocal hwin).eq_of_nhds, sub_self, norm_zero]
    exact G.commonBound_positive.le
  · obtain ⟨j', hj'p, hcol⟩ := hcollar
    obtain ⟨θ, hθ, hθeq⟩ := ((G.packet i sign).joinRule j' hj'p).real_range z hcol
    have hinterpolation := (G.packet i sign).interpolation j' hj'p z hcol hz hwin
    rw [← hθeq] at hinterpolation
    rcases lt_trichotomy j' j with hlt | heq | hgt
    · have hj0 : 0 < j.val := by have : j'.val < j.val := hlt; omega
      have hprev : (⟨j.val - 1, by omega⟩ : Fin m) = j' := by
        by_contra hne
        have hprevVal : j.val - 1 ≠ j'.val := by
          intro h
          apply hne
          exact Fin.ext h
        have hleval : j'.val < j.val - 1 := by omega
        have hle : j' < (⟨j.val - 1, by omega⟩ : Fin m) := by
          change j'.val < j.val - 1
          exact hleval
        have hsep := coupledValue_collar_edges_separated (A.test i).geometry sign hcommon hle
        have hbottom := hlower hj0
        have hupper := (abs_lt.mp hcol.2).2
        linarith
      have hnext :
          (⟨j'.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj'p) p.isLt⟩ : Fin m) = j := by
        apply Fin.ext
        have := congrArg Fin.val hprev
        simp only at this ⊢
        omega
      have herr := (G.packet i sign).join_error j' hj'p z hcol hwin
      have herr' : ‖((G.packet i sign).piece j' hj'p.le).jet [] z -
          ((G.packet i sign).piece ⟨j'.val + 1,
            Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj'p) p.isLt⟩
            (by change j'.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj'p)).jet [] z‖ ≤
          G.commonBound := herr.trans (hjoin_bound j' hj'p hcol)
      have hpieceEq :
          ((G.packet i sign).piece ⟨j'.val + 1,
            Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj'p) p.isLt⟩
            (by change j'.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj'p)).jet [] z =
          ((G.packet i sign).piece j hj).jet [] z := by
        cases hnext
        rfl
      calc
        _ = ‖(1 - (θ : ℂ)) * ((G.packet i sign).piece j' hj'p.le).jet [] z +
              (θ : ℂ) * ((G.packet i sign).piece ⟨j'.val + 1,
                Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj'p) p.isLt⟩
                (by change j'.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj'p)).jet [] z -
              ((G.packet i sign).piece j hj).jet [] z‖ := by rw [hinterpolation]
        _ = ‖(1 - (θ : ℂ)) * ((G.packet i sign).piece j' hj'p.le).jet [] z +
              (θ : ℂ) * ((G.packet i sign).piece ⟨j'.val + 1,
                Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj'p) p.isLt⟩
                (by change j'.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj'p)).jet [] z -
              ((G.packet i sign).piece ⟨j'.val + 1,
                Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj'p) p.isLt⟩
                (by change j'.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj'p)).jet [] z‖ := by
                rw [hpieceEq]
        _ ≤ ‖((G.packet i sign).piece j' hj'p.le).jet [] z -
            ((G.packet i sign).piece ⟨j'.val + 1,
              Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj'p) p.isLt⟩
              (by change j'.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj'p)).jet [] z‖ :=
              coupledValue_norm_interpolation_sub_right_le _ _ hθ
        _ ≤ G.commonBound := herr'
    · have hjs : j < p := by simpa only [heq] using hj'p
      subst j'
      have herr := (G.packet i sign).join_error j hjs z hcol hwin
      have herr' : ‖((G.packet i sign).piece
          ⟨j.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hjs) p.isLt⟩
          (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hjs)).jet [] z -
          ((G.packet i sign).piece j hj).jet [] z‖ ≤ G.commonBound := by
        rw [norm_sub_rev]
        exact (herr.trans (hjoin_bound j hjs hcol))
      rw [hinterpolation]
      exact coupledValue_norm_affine_interpolation_sub_le hθ
        (by rw [sub_self, norm_zero]; exact G.commonBound_positive.le) herr'
    · exfalso
      have hsep := coupledValue_collar_edges_separated (A.test i).geometry sign hcommon hgt
      have hupper := (abs_lt.mp hcol.2).1
      have htop' := htop (lt_trans hgt hj'p)
      linarith

end Hilbert16.Separation
