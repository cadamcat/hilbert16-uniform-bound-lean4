import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.ZeroTargets.Pending.TerminalOfLater
import Hilbert16.ZeroTargets.TerminalIsolation
/-!
# The terminal isolation on a successor state

`terminalIsolation_of_later` with the later state given by its relations to the prefix (request
extension, same path, anchor, lifts, retained joins), as successor families provide them, instead of
`V.next`. Every other field is the terminal source's.
Source: 03-separation.tex:106–112,435–500,1065–1147,1226–1238.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint Hilbert16.ZeroTargets

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- Use the terminal source on a later state after both real-ray
windows have begun. The narrowed terminal domain supplies the later window.
Source: 03-separation.tex:91–112,435–500,1065–1147,1226–1238. -/
def terminalIsolationOfSuccessor {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (last : p.val + 1 = m)
    (earlier : EarlierTerminalZero G a) (next : SelectedCoupledPrefix V p ell)
    (hext : LaterRequestExtension G.request next.request)
    (hpath : SamePacketPath G.test next.test)
    (hanchor : G.test.workingAnchor ≤ next.test.workingAnchor)
    (hlifts : (next.evaluation ()).lift = (G.evaluation ()).lift)
    (hjoins : ∀ sign j, j < p →
      next.test.geometry.epsilon j = G.test.geometry.epsilon j ∧
      ∀ u, (next.test.geometry.room sign j).start < u → (G.test.geometry.room sign j).start < u →
        (next.test.geometry.room sign j).good u = (G.test.geometry.room sign j).good u)
    (src : TerminalIsolationSource next a last earlier)
    (L : ℝ) (hL : src.left ≤ L)
    (old : ∀ u, L < u → G.test.InWindow G.coupled.bounds.threshold u)
    (win : ∀ sign z, z ∈ terminalCoupledDomain src.narrowing.geometry sign p →
      next.test.InWindow next.coupled.bounds.threshold z.re)
    (hreal : ∀ sign (u : ℝ), (u : ℂ) ∈ coupledDomain G.test.geometry sign p →
      (u : ℂ) ∈ coupledDomain next.test.geometry sign p →
      G.test.InWindow G.coupled.bounds.threshold u →
      next.test.InWindow next.coupled.bounds.threshold u →
      (next.coupled.packet () sign).value u = (G.coupled.packet () sign).value u) :
    TerminalIsolation G a last earlier where
  next := next
  extension := hext
  same_path := hpath
  anchor := hanchor
  lifts := hlifts
  joins := hjoins
  lastFree := src.lastFree
  last_free := src.last_free
  narrowing := src.narrowing
  domain_open := src.domain_open
  normalizer := src.normalizer
  normalizer_formula := src.normalizer_formula
  normalizer_holomorphic := src.normalizer_holomorphic
  value := src.value
  value_formula := src.value_formula
  smooth := src.smooth
  overlap := terminalOverlap_of_control next.control () src.narrowing
    src.normalizer src.value src.value_formula
  far := next.control.far
  left := L
  left_after_start := src.left_after_start.trans_le hL
  ready_forward := fun u hu => src.ready_forward u (hL.trans hu)
  value_preserved := by
    intro sign u hu hG
    have hz := src.ray_covered sign u (hL.trans_lt hu)
    exact hreal sign u hG (src.narrowing.coupled_subset sign hz.1) (old u hu) (win sign _ hz)
  ray_covered := fun sign u hu => src.ray_covered sign u (hL.trans_lt hu)
  boundary_covered := fun sign u hu => src.boundary_covered sign u (hL.trans_lt hu)
  coefficient_room := src.coefficient_room
  earlier_room := src.earlier_room
  constant := src.constant
  constant_positive := src.constant_positive
  precision := src.precision
  precision_positive := src.precision_positive
  bounded := fun sign z hz hu => src.bounded sign z hz (hL.trans_lt hu)
  evaluation := src.evaluation
  isolation := fun sign word hw z hz hu => src.isolation sign word hw z hz (hL.trans_lt hu)
  boundary_error := fun sign u hu => src.boundary_error sign u (hL.trans_lt hu)
  source := src.source
  source_value := src.source_value
  source_mechanism := src.source_mechanism
  source_cost := src.source_cost
  source_precision := src.source_precision
  source_prefactor := src.source_prefactor
  exact_defect := fun sign z hz hu => src.exact_defect sign z hz (hL.trans_lt hu)

end Hilbert16.Separation
