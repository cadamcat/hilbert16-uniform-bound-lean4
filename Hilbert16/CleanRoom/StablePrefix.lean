import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StableSlice
import Hilbert16.CleanRoom.StructuralList
/-! # The correction at every position of the list

At each step retain the comparison with the earlier anchors, using
the same subsequence for the power radius and the transported point.
Stores and exact moves preserve the comparison without a further
domain restriction.
Source: `05-elimination.tex:319–332,383–400,425–435,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I W E : Endpoint source}
  {h : I.Earlier W} {tail : W.Earlier E} {free : Fin r → Fin I.k}
  {ρ : ℕ → ℝ} {pw : ℕ}

theorem Earlier.compare {U : Endpoint source} (a : U.Earlier E) (b : W.Earlier E) :
    U.Earlier W ∨ W.Earlier U := by
  rcases le_total U.path.length W.path.length with le | le
  · have eq := b.atStep_le le
    rw [a.atStep_length] at eq
    have earlier := W.atStep_earlier U.path.length
    rw [← eq] at earlier
    exact Or.inl earlier
  · have eq := a.atStep_le le
    rw [b.atStep_length] at eq
    have earlier := U.atStep_earlier W.path.length
    rw [← eq] at earlier
    exact Or.inr earlier

def StableThrough (I W : Endpoint source) (free : Fin r → Fin I.k)
    (ρ : ℕ → ℝ) (pw : ℕ) : Prop :=
  ∀ {U : Endpoint source}, I.Earlier U → ∀ (last : U.Earlier W) (hk : I.k = U.k),
    last.Stable (fun j => Fin.cast hk (free j)) ρ pw

theorem StableThrough.trans (prior : I.StableThrough W free ρ pw) (tail : W.Earlier E)
    (hk : I.k = W.k)
    (after : W.StableThrough E (fun j => Fin.cast hk (free j)) (ρ ∘ W.indexAt E tail) pw)
    (room : RoomIn W.anchors.point ρ pw (frozenSlice (fun j => Fin.cast hk (free j)) W.anchors.point)
      W.field.core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    I.StableThrough E free (ρ ∘ W.indexAt E tail) pw := by
  intro U start last dim
  rcases last.compare tail with early | late
  · have move := after (Or.inl rfl) tail rfl
    simp only [Fin.cast_eq_self] at move
    exact (prior start early dim).trans (fun _ => rfl) move room unit
  · have move := after late last (hk.symm.trans dim)
    simpa only [Fin.cast_cast] using move

theorem Earlier.eq_of_le {U : Endpoint source} (a : U.Earlier E)
    (le : E.path.length ≤ U.path.length) : U = E := by
  rcases a with eq | ⟨p, hp, rfl⟩
  · exact eq
  · exact False.elim ((E.ordered.length_before hp).not_ge le)

theorem Earlier.before_last {U : Endpoint source} (a : U.Earlier E) (b : W.Earlier E)
    (step : E.path.length ≤ W.path.length + 1) : U.Earlier W ∨ U = E := by
  by_cases le : U.path.length ≤ W.path.length
  · have eq := b.atStep_le le
    rw [a.atStep_length] at eq
    have earlier := W.atStep_earlier U.path.length
    rw [← eq] at earlier
    exact Or.inl earlier
  · exact Or.inr (a.eq_of_le (by omega))

theorem Earlier.Stable.refl (h : I.Earlier I) (pos : ∀ᶠ i in atTop, 0 < ρ i) :
    h.Stable free ρ pw :=
  Stable.of_kept (Eventually.of_forall fun _ => by rw [inputAt_refl, indexAt_refl]; rfl) pos

theorem StableThrough.refl (I : Endpoint source) {free : Fin r → Fin I.k}
    (pos : ∀ᶠ i in atTop, 0 < ρ i) : I.StableThrough I free ρ pw := by
  intro U start last hk
  have le : I.path.length ≤ U.path.length := by
    rcases start with eq | ⟨p, hp, rfl⟩
    · rw [eq]
    · exact (U.ordered.length_before hp).le
  obtain rfl := last.eq_of_le le
  exact Earlier.Stable.refl _ pos

theorem StableThrough.single (move : h.Stable free ρ pw)
    (step : W.path.length ≤ I.path.length + 1) (pos : ∀ᶠ i in atTop, 0 < ρ i) :
    I.StableThrough W free ρ pw := by
  intro U start last dim
  rcases last.before_last h step with left | rfl
  · have le : U.path.length ≤ I.path.length := by
      rcases left with eq | ⟨p, hp, rfl⟩
      · rw [eq]
      · exact (I.ordered.length_before hp).le
    obtain rfl := start.eq_of_le le
    simpa only [Fin.cast_eq_self] using move
  · exact Earlier.Stable.refl _ pos

theorem StableThrough.extend_kept (prior : I.StableThrough W free ρ pw)
    (kept : W.AnchorsKept E tail)
    (step : E.path.length ≤ W.path.length + 1) (pos : ∀ᶠ i in atTop, 0 < ρ i) :
    I.StableThrough E free (ρ ∘ W.indexAt E tail) pw := by
  intro U start last dim
  rcases last.before_last tail step with left | rfl
  · exact (prior start left dim).trans_kept kept
  · exact Earlier.Stable.refl _ ((indexAt_strictMono tail).tendsto_atTop.eventually pos)

#print axioms Earlier.compare
#print axioms StableThrough.refl
#print axioms StableThrough.single
#print axioms StableThrough.extend_kept
#print axioms StableThrough.trans

end Hilbert16.CleanRoom.Endpoint
