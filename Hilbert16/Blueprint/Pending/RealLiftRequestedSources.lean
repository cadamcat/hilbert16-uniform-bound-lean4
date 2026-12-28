import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.RealLiftSourceCopies
import Hilbert16.Blueprint.Systems
/-! # Requested physical source objects under real-lift reselection -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A raw source object represents a listed label or an owned use of the same label.
See 03-separation.tex:91–147,174–205 and 04-calculus.tex:407–429. -/
private theorem requestedSourceObject_raw_iff {C : PacketCore Tag F n b}
    (R : PacketRequest m n k b) (sign : Bool) (j : Fin m) (s : Bool)
    (lab : PacketLabel m) :
    RequestedSourceObject R sign j (PacketAtom.raw (C := C) s lab) ↔
      ∃ α : Space j.val, s = sign ∧ lab = ⟨j.castSucc, α⟩ ∧
        R.RequestedMainLabel sign ⟨j.castSucc, α⟩ := by
  constructor
  · intro h
    rcases h with ⟨α, heq, hmem⟩ | ⟨_, heq⟩ | ⟨_, _, heq, _⟩
    · simp only [PacketAtom.raw.injEq] at heq
      rcases heq with ⟨hs, hlab⟩
      exact ⟨α, hs, hlab, hmem⟩
    · simp only [reduceCtorEq] at heq
    · simp only [reduceCtorEq] at heq
  · rintro ⟨α, rfl, rfl, hmem⟩
    exact Or.inl ⟨α, rfl, hmem⟩

private theorem requestedSourceObject_background_iff {C : PacketCore Tag F n b}
    (R : PacketRequest m n k b) (sign : Bool) (j : Fin m) (s : Bool)
    (band node : Fin m) :
    RequestedSourceObject R sign j
        (PacketAtom.background (C := C) s band node) ↔
      s = sign ∧ band = j := by
  constructor
  · intro h
    rcases h with ⟨_, heq, _⟩ | ⟨_, heq⟩ | ⟨_, _, heq, _⟩
    · simp only [reduceCtorEq] at heq
    · simp only [PacketAtom.background.injEq] at heq
      rcases heq with ⟨hs, hband, _⟩
      exact ⟨hs, hband⟩
    · simp only [reduceCtorEq] at heq
  · rintro ⟨rfl, rfl⟩
    exact Or.inr (Or.inl ⟨node, rfl⟩)

private theorem requestedSourceObject_backgroundRaw_iff {C : PacketCore Tag F n b}
    (R : PacketRequest m n k b) (sign : Bool) (j node : Fin m) (s : Bool)
    (lab : PacketLabel m) :
    RequestedSourceObject R sign j
        (PacketAtom.backgroundRaw (C := C) node s lab) ↔
      ∃ α : Space j.val, s = sign ∧ lab = ⟨j.castSucc, α⟩ ∧
        RequestedBackgroundLabel R sign j α node := by
  constructor
  · intro h
    rcases h with ⟨_, heq, _⟩ | ⟨_, heq⟩ | ⟨l, α, heq, hreq⟩
    · simp only [reduceCtorEq] at heq
    · simp only [reduceCtorEq] at heq
    · simp only [PacketAtom.backgroundRaw.injEq] at heq
      rcases heq with ⟨hnode, hs, hlab⟩
      subst hnode
      exact ⟨α, hs, hlab, hreq⟩
  · rintro ⟨α, rfl, rfl, hreq⟩
    exact Or.inr (Or.inr ⟨node, α, rfl, hreq⟩)

private theorem requestedSourceObject_logarithm_false {C : PacketCore Tag F n b}
    (R : PacketRequest m n k b) (sign : Bool) (j : Fin m) (s : Bool)
    (band node : Fin m) :
    ¬ RequestedSourceObject R sign j
        (PacketAtom.logarithm (C := C) s band node) := by
  intro h
  rcases h with ⟨_, heq, _⟩ | ⟨_, heq⟩ | ⟨_, _, heq, _⟩ <;>
    simp only [reduceCtorEq] at heq

private theorem requestedSourceObject_cutoff_false {C : PacketCore Tag F n b}
    (R : PacketRequest m n k b) (sign : Bool) (j : Fin m) (c : C.Cutoff) :
    ¬ RequestedSourceObject R sign j (PacketAtom.cutoff (C := C) c) := by
  intro h
  rcases h with ⟨_, heq, _⟩ | ⟨_, heq⟩ | ⟨_, _, heq, _⟩ <;>
    simp only [reduceCtorEq] at heq

/-- Inspect the atom constructor and retain exactly the original request
membership. Raw labels, backgrounds and explicit background domain uses keep
their sign, band and label; logarithms and cutoff atoms remain unrequested.
Source: 03-separation.tex:91–112,174–205; 04-calculus.tex:101–127. -/
theorem requestedSourceObject_toOriginalRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    (R : PacketRequest m n k b) (sign : Bool) (j : Fin m)
    (a : PacketAtom (C.reselectRealLift L hL)) :
    RequestedSourceObject R sign j (a.toOriginalRealLift C L hL) ↔
      RequestedSourceObject R sign j a := by
  cases a with
  | raw s lab =>
    exact (requestedSourceObject_raw_iff (C := C) R sign j s lab).trans
      (requestedSourceObject_raw_iff (C := C.reselectRealLift L hL) R sign j s lab).symm
  | backgroundRaw node s lab =>
    exact (requestedSourceObject_backgroundRaw_iff (C := C) R sign j node s lab).trans
      (requestedSourceObject_backgroundRaw_iff (C := C.reselectRealLift L hL)
        R sign j node s lab).symm
  | background s band node =>
    exact (requestedSourceObject_background_iff (C := C) R sign j s band node).trans
      (requestedSourceObject_background_iff (C := C.reselectRealLift L hL)
        R sign j s band node).symm
  | logarithm s band node =>
    exact iff_of_false
      (requestedSourceObject_logarithm_false (C := C) R sign j s band node)
      (requestedSourceObject_logarithm_false (C := C.reselectRealLift L hL)
        R sign j s band node)
  | cutoff c =>
    exact iff_of_false
      (requestedSourceObject_cutoff_false (C := C) R sign j c)
      (requestedSourceObject_cutoff_false (C := C.reselectRealLift L hL) R sign j c)

end Hilbert16.Blueprint
