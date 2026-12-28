import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRetainedPieceSources
import Hilbert16.CleanRoom.Calculus.AngularWorkingChildRate
/-! # Physical rate bounds from the sources of the pieces

A coupled piece source retains half of the physical rate of its
original raw or background source. The seam sources use the entering
and inherited join precisions. Source: 03-separation.tex:174–205,521–700,1065–1116.
-/

set_option autoImplicit false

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

/-- The exact selected coupled sources inherit a prescribed rate from
their original indices, or satisfy it by the numerical seam payment. -/
theorem measured_coupledSource_floor_of_origins (B : DifferentiatedPacketBounds A E)
    {r : ℝ} (origins : ∀ i sign q,
      let j := (G.packet i sign).sourceBand q
      PieceSourceOrigin B i sign j ⟨j.castSucc, prefixCoefficients ell j⟩ ((G.packet i sign).source q) ∨
        r ≤ ((G.packet i sign).source q).precision * ((G.packet i sign).source q).costLower)
    (read : ι → Bool → ℂ → ∀ {j : Fin m}, SourceMechanism C j → Prop)
    (floor : ∀ i sign j z (a : PacketSourceIndex B.toUniformPacketBounds),
      a.member = i → a.sign = sign → a.band = j →
      (a.atom = .raw sign ⟨j.castSucc, prefixCoefficients ell j⟩ ∨ ∃ l, a.atom = .background sign j l) →
      a.word = [] → a.direction = .path → z ∈ a.active → read i sign z a.term.mechanism →
      2 * r ≤ a.term.precision * a.term.costLower) :
    ∀ i sign q z, ((G.packet i sign).source q).value z ≠ 0 →
      read i sign z ((G.packet i sign).source q).mechanism →
      r ≤ ((G.packet i sign).source q).precision * ((G.packet i sign).source q).costLower := by
  intro i sign q z active selected
  rcases origins i sign q with origin | rate
  · have paid := origin.measured_floor_of_read active (read i sign z) selected (floor i sign _ z)
    linarith only [paid]
  · exact rate

#print axioms PieceSourceOrigin.measured_floor_of_read
#print axioms measured_coupledSource_floor_of_origins

end Hilbert16.CleanRoom
