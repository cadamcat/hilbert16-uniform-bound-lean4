import Hilbert16.CleanRoom.Calculus.AngularRetainedPieceSources
import Hilbert16.CleanRoom.Calculus.AngularWorkingChildRate
/-! # Physical rate bounds from the sources of the pieces

A coupled piece source retains half of the physical rate of its
original raw or background source. The seam sources use the entering
and inherited join precisions. Source: 03-separation.tex:174–205,521–700,1065–1116.
-/

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

private theorem mechanism_read_iff {j j' : Fin m} {M : SourceMechanism C j}
    {M' : SourceMechanism C j'} (band : j = j') (mechanism : HEq M M')
    (read : ∀ {l : Fin m}, SourceMechanism C l → Prop) : read M ↔ read M' := by
  subst j'
  rw [eq_of_heq mechanism]

/-- The measured source bound can be asked only for the mechanism being read. -/
theorem PieceSourceOrigin.measured_floor_of_read {B : DifferentiatedPacketBounds A E} {i : ι}
    {sign : Bool} {j : Fin m} {label : PacketLabel m} {H : RateThreshold m}
    {s : PacketSource (E i) sign j H} (origin : PieceSourceOrigin B i sign j label s)
    {r : ℝ} {z : ℂ} (active : s.value z ≠ 0)
    (read : ∀ {l : Fin m}, SourceMechanism C l → Prop) (selected : read s.mechanism)
    (floor : ∀ a : PacketSourceIndex B.toUniformPacketBounds,
      a.member = i → a.sign = sign → a.band = j →
      (a.atom = .raw sign label ∨ ∃ l, a.atom = .background sign j l) →
      a.word = [] → a.direction = .path → z ∈ a.active → read a.term.mechanism →
      r ≤ a.term.precision * a.term.costLower) :
    r / 2 ≤ s.precision * s.costLower := by
  obtain ⟨a, hi, hs, hj, atom, word, dir, mechanism, _, precision, lower, aActive⟩ := origin
  have payment := floor a hi hs hj atom word dir (aActive z active)
    ((mechanism_read_iff hj.symm mechanism read).mp selected)
  rw [precision, lower, mul_assoc]
  linarith only [payment]

end Hilbert16.CleanRoom
