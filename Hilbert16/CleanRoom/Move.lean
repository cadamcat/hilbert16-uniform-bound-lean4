import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
/-! # Independent changes of ordinary variables -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n l k d : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}

/-- All passive entries are specified before the change. A zero
section projects the ordinary point, retaining the old free coordinates.
Source: `05-elimination.tex:35–58,723–748,878–941`. -/
inductive Move : {n l : ℕ} → Space n → Space l → Type
  | affine {n : ℕ} (b c : Space n) (L : Space n ≃L[ℝ] Space n) : Move b c
  | passive {n q : ℕ} (b : Space n) (r : Space q) (u : ℕ → Space q)
      (converges : Tendsto u atTop (𝓝 r)) : Move b (Fin.append b r)
  | section (n : ℕ) : Move (0 : Space (n + 1)) (0 : Space n)

namespace Move

def insert {𝕜 : Type} [Zero 𝕜] (n k : ℕ) (x : Fin (n + k) → 𝕜) :
    Fin ((n + 1) + k) → 𝕜 :=
  Fin.append (Fin.snoc (fun j => x (Fin.castAdd k j)) 0)
    (fun j => x (Fin.natAdd n j))

def remove (n k : ℕ) (x : Space ((n + 1) + k)) : Space (n + k) :=
  Fin.append (fun j => x (Fin.castAdd k (Fin.castSucc j)))
    (fun j => x (Fin.natAdd (n + 1) j))

def ordinary : {n l : ℕ} → {b : Space n} → {c : Space l} → Move b c → Space l → Space n
  | _, _, _, _, .affine b c L => affineOrdinaryMap b c L
  | _, _, _, _, .passive (n := n) (q := q) _ _ _ _ => passiveOrdinaryProjection n q
  | _, _, _, _, .section _ => fun t => Fin.snoc t 0

def input (k : ℕ) : {n l : ℕ} → {b : Space n} → {c : Space l} →
    Move b c → Space (l + k) → Space (n + k)
  | _, _, _, _, .affine b c L => affinePacketInput k b c L
  | _, _, _, _, .passive (n := n) (q := q) _ _ _ _ => passiveInputProjection n q k
  | _, _, _, _, .section n => insert n k

def complexInput (k : ℕ) : {n l : ℕ} → {b : Space n} → {c : Space l} →
    Move b c → ComplexSpace (l + k) → ComplexSpace (n + k)
  | _, _, _, _, .affine b c L => complexAffinePacketInput k b c L
  | _, _, _, _, .passive (n := n) (q := q) _ _ _ _ => passiveInputProjection n q k
  | _, _, _, _, .section n => insert n k

def sample (k : ℕ) : {n l : ℕ} → {b : Space n} → {c : Space l} →
    Move b c → (ℕ → Space (n + k)) → ℕ → Space (l + k)
  | _, _, _, _, .affine b c L, x, a => affinePacketInput k c b L.symm (x a)
  | _, _, _, _, .passive (n := n) (q := q) _ _ u _, x, a =>
    passiveInputInsert n q k (x a) (u a)
  | _, _, _, _, .section n, x, a => remove n k (x a)

variable (M : Move b c) (Y : Fin (d + 1) → RealPacketField Tag F n b)

def calculate := Stage.pull Y c M.ordinary (M.input k) (M.complexInput k)

def slots (ok : (M.calculate Y).isSome) :=
  Stage.fields ((M.calculate Y).get ok).val ((M.calculate Y).get ok).property.1

theorem ready (ok : (M.calculate Y).isSome) : Stage.Ready (M.slots Y ok) :=
  Stage.ready_fields _ ((M.calculate Y).get ok).property.1

theorem actual (ok : (M.calculate Y).isSome) (i : Fin (d + 1)) {x : Space (l + k)}
    (hx : x ∈ (M.slots Y ok i).core.realDomain) :
    M.input k x ∈ (Y i).core.realDomain ∧
    (M.slots Y ok i).value x = (Y i).value (M.input k x) := by
  have H := ((M.calculate Y).get ok).property.2 i
  exact ⟨(H.2.1 x).mp hx, (congrArg Complex.re (H.2.2.1 x hx).1).trans (Complex.ofReal_re _)⟩

#print axioms calculate
#print axioms actual

end Move
end Hilbert16.CleanRoom
