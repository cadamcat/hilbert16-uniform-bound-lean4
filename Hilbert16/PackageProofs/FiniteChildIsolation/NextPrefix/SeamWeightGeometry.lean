import Mathlib.Order.Fin.Basic
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
/-!
# Ordered collars and their original edges

Nested contours order every earlier collar below every later collar.
The resulting edge inequalities apply on the entire original forward ray.
Source: 03-separation.tex:174–205,270–294,379–411.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem side_height_strictMono {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : geometry.commonStart < u) :
    StrictMono (fun j => (geometry.room sign j).side u) := by
  cases m with
  | zero => exact fun i => Fin.elim0 i
  | succ m =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    have hj : (geometry.room sign j.castSucc).start < u := by
      rw [geometry.common_start]; exact hu
    have hn : (geometry.room sign j.succ).start < u := by
      rw [geometry.common_start]; exact hu
    have hnest := geometry.contours_nested sign j.castSucc (Nat.succ_lt_succ j.isLt) u hu
    have hside := (geometry.room sign j.castSucc).side_positive u hj
    have hnextside := (geometry.room sign j.succ).side_positive u hn
    have hnextcollar := (geometry.room sign j.succ).collar_positive u hn
    have hnext := ((geometry.room sign j.succ).ordered u hn).2.1
    change (geometry.room sign j.castSucc).side u +
      (geometry.room sign j.castSucc).sideWidth u <
        (geometry.room sign j.succ).good u - (geometry.room sign j.succ).collarWidth u at hnest
    linarith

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

theorem mem_collar_of_between_edges {sign : Bool} (B : BandRoom sign) {z : ℂ}
    (hstart : B.start < z.re)
    (hleft : B.good z.re - B.collarWidth z.re < signedHeight sign z)
    (hright : signedHeight sign z < B.good z.re + B.collarWidth z.re) : z ∈ B.collar := by
  have horder := B.ordered z.re hstart
  have hside := B.side_positive z.re hstart
  exact ⟨⟨hstart, horder.1.trans hleft, by linarith [horder.2.1, horder.2.2]⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩⟩

theorem seam_collar_lower_mono {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : geometry.commonStart < u) {j l : Fin m} (hjl : j ≤ l) :
    (geometry.room sign j).good u - (geometry.room sign j).collarWidth u ≤
      (geometry.room sign l).good u - (geometry.room sign l).collarWidth u := by
  rcases eq_or_lt_of_le hjl with rfl | h
  · rfl
  · have hsep := collar_edges_separated geometry sign hu h
    have hs : (geometry.room sign j).start < u := by rwa [geometry.common_start]
    have hw := (geometry.room sign j).collar_positive u hs
    linarith

theorem seam_collar_upper_mono {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : geometry.commonStart < u) {j l : Fin m} (hjl : j ≤ l) :
    (geometry.room sign j).good u + (geometry.room sign j).collarWidth u ≤
      (geometry.room sign l).good u + (geometry.room sign l).collarWidth u := by
  rcases eq_or_lt_of_le hjl with rfl | h
  · rfl
  · have hsep := collar_edges_separated geometry sign hu h
    have hs : (geometry.room sign l).start < u := by rwa [geometry.common_start]
    have hw := (geometry.room sign l).collar_positive u hs
    linarith

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
