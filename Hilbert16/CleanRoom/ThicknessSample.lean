import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ThicknessMap
/-! # The anchors of the thickness change

The passive move inserts the ratio after the old transverse coordinate
and the swap puts it before. So the moved anchor carries the ratio in
the fresh coordinate and the old transverse coordinate last.
Source: `05-elimination.tex:233–262,345–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem Replacement.swap_symm_apply (n : ℕ) (y : Space (n + 2)) (i : Fin (n + 2)) :
    (Replacement.swap n).symm y i = y (Equiv.swap (Fin.last (n + 1)) (Fin.last n).castSucc i) := by
  have involutive : (Replacement.swap n).symm y = Replacement.swap n y := by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    funext j
    rw [Replacement.swap_apply, Replacement.swap_apply, Equiv.swap_apply_self]
  rw [involutive, Replacement.swap_apply]

/-- The ordinary part of the thickness sample is the swapped passive
insertion. -/
theorem thickness_sample_ordinary {n K : ℕ} (b : Space n) (u : Space 1) (ratio : ℕ → Space 1)
    (hu : Tendsto ratio atTop (𝓝 u)) (x : ℕ → Space ((n + 1) + K)) (a : ℕ) (i : Fin (n + 2)) :
    (Move.affine (Fin.append (Fin.append b (0 : Space 1)) u)
        (Fin.append (Fin.append b u) (0 : Space 1)) (Replacement.swap n)).sample K
      ((Move.passive (Fin.append b (0 : Space 1)) u ratio hu).sample K x) a (Fin.castAdd K i) =
      passiveInputInsert (n + 1) 1 K (x a) (ratio a)
        (Fin.castAdd K (Equiv.swap (Fin.last (n + 1)) (Fin.last n).castSucc i)) := by
  have base : ∀ j : Fin (n + 2),
      (Fin.append (Fin.append b u) (0 : Space 1) : Space (n + 1 + 1)) j =
        (Fin.append (Fin.append b (0 : Space 1)) u : Space (n + 1 + 1))
          (Equiv.swap (Fin.last (n + 1)) (Fin.last n).castSucc j) := by
    intro j
    induction j using Fin.lastCases with
    | last =>
      rw [Equiv.swap_apply_left]
      rw [show (Fin.last (n + 1) : Fin (n + 1 + 1)) = Fin.natAdd (n + 1) (0 : Fin 1) from rfl,
        Fin.append_right, show ((Fin.last n).castSucc : Fin (n + 1 + 1)) =
          Fin.castAdd 1 (Fin.natAdd n (0 : Fin 1)) from rfl, Fin.append_left, Fin.append_right]
    | cast j =>
      induction j using Fin.lastCases with
      | last =>
        rw [Equiv.swap_apply_right]
        rw [show ((Fin.last n).castSucc : Fin (n + 1 + 1)) =
          Fin.castAdd 1 (Fin.natAdd n (0 : Fin 1)) from rfl, Fin.append_left, Fin.append_right,
          show (Fin.last (n + 1) : Fin (n + 1 + 1)) = Fin.natAdd (n + 1) (0 : Fin 1) from rfl,
          Fin.append_right]
      | cast j =>
        have ne₁ : (j.castSucc.castSucc : Fin (n + 2)) ≠ Fin.last (n + 1) := by
          intro h
          have := congrArg Fin.val h
          simp only [Fin.coe_castSucc, Fin.val_last] at this
          omega
        have ne₂ : (j.castSucc.castSucc : Fin (n + 2)) ≠ (Fin.last n).castSucc := by
          intro h
          have := congrArg Fin.val h
          simp only [Fin.coe_castSucc, Fin.val_last] at this
          omega
        rw [Equiv.swap_apply_of_ne_of_ne ne₁ ne₂]
        rw [show (j.castSucc.castSucc : Fin (n + 1 + 1)) = Fin.castAdd 1 (Fin.castAdd 1 j) from rfl,
          Fin.append_left, Fin.append_left, Fin.append_left, Fin.append_left]
  simp only [Move.sample, affinePacketInput_ordinary, affineOrdinaryMap, Pi.add_apply,
    Pi.sub_apply, Replacement.swap_symm_apply]
  rw [base i]
  ring

/-- The moved anchor carries the ratio in the fresh coordinate. -/
theorem thickness_sample_fresh {n K : ℕ} (b : Space n) (u : Space 1) (ratio : ℕ → Space 1)
    (hu : Tendsto ratio atTop (𝓝 u)) (x : ℕ → Space ((n + 1) + K)) (a : ℕ) :
    (Move.affine (Fin.append (Fin.append b (0 : Space 1)) u)
        (Fin.append (Fin.append b u) (0 : Space 1)) (Replacement.swap n)).sample K
      ((Move.passive (Fin.append b (0 : Space 1)) u ratio hu).sample K x) a
        (Fin.castAdd K (Replacement.fresh n)) = ratio a 0 := by
  rw [show (Replacement.fresh n : Fin (n + 2)) = (Fin.last n).castSucc from rfl,
    thickness_sample_ordinary, Equiv.swap_apply_right]
  show Fin.append (Fin.append (fun j => x a (Fin.castAdd K j)) (ratio a))
    (fun j => x a (Fin.natAdd (n + 1) j)) (Fin.castAdd K (Fin.natAdd (n + 1) (0 : Fin 1))) = _
  rw [Fin.append_left, Fin.append_right]

/-- The moved anchor carries the old transverse coordinate last. -/
theorem thickness_sample_transverse {n K : ℕ} (b : Space n) (u : Space 1) (ratio : ℕ → Space 1)
    (hu : Tendsto ratio atTop (𝓝 u)) (x : ℕ → Space ((n + 1) + K)) (a : ℕ) :
    (Move.affine (Fin.append (Fin.append b (0 : Space 1)) u)
        (Fin.append (Fin.append b u) (0 : Space 1)) (Replacement.swap n)).sample K
      ((Move.passive (Fin.append b (0 : Space 1)) u ratio hu).sample K x) a
        (Fin.castAdd K (Fin.last (n + 1))) = x a (Fin.castAdd K (Fin.last n)) := by
  rw [thickness_sample_ordinary, Equiv.swap_apply_left]
  show Fin.append (Fin.append (fun j => x a (Fin.castAdd K j)) (ratio a))
    (fun j => x a (Fin.natAdd (n + 1) j)) (Fin.castAdd K (Fin.castAdd 1 (Fin.last n))) = _
  rw [Fin.append_left, Fin.append_left]

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The input of a later prefix through four intermediate steps. -/
theorem Endpoint.inputAt_chain4 {E₀ E₁ E₂ E₃ E₄ : Endpoint source}
    (h01 : E₀.Earlier E₁) (h12 : E₁.Earlier E₂) (h23 : E₂.Earlier E₃) (h34 : E₃.Earlier E₄)
    {f₁ : Space (E₁.n + E₁.k) → Space (E₀.n + E₀.k)} {f₂ : Space (E₂.n + E₂.k) → Space (E₁.n + E₁.k)}
    {f₃ : Space (E₃.n + E₃.k) → Space (E₂.n + E₂.k)} {f₄ : Space (E₄.n + E₄.k) → Space (E₃.n + E₃.k)}
    (e01 : E₀.inputAt E₁ h01 = f₁) (e12 : E₁.inputAt E₂ h12 = f₂) (e23 : E₂.inputAt E₃ h23 = f₃)
    (e34 : E₃.inputAt E₄ h34 = f₄) (h04 : E₀.Earlier E₄) (x : Space (E₄.n + E₄.k)) :
    E₀.inputAt E₄ h04 x = f₁ (f₂ (f₃ (f₄ x))) := by
  have c1 := Endpoint.inputAt_trans (h01.trans h12 |>.trans h23) h34
  have c2 := Endpoint.inputAt_chain3 h01 h12 h23 e01 e12 e23 (h01.trans h12 |>.trans h23)
  subst e34
  change E₀.inputAt E₄ (((h01.trans h12).trans h23).trans h34) x = _
  rw [c1, Function.comp_apply, c2]

#print axioms thickness_sample_fresh
#print axioms thickness_sample_transverse
#print axioms Endpoint.inputAt_chain4
#print axioms Replacement.swap_symm_apply
#print axioms thickness_sample_ordinary

end Hilbert16.CleanRoom
