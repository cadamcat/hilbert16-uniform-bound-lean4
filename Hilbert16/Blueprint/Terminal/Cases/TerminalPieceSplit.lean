import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge

/-!
# `TerminalPieceSplit`

One declaration of `Hilbert16.Blueprint.Terminal.Cases`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- A finite subanalytic refinement of one identity piece by further real
cuts, with a terminal scalar form and a catalog on every refined piece. The
refined pieces lie in the piece and are dense in each of its physical fibers,
so the cut points are frontier points of refined pieces; boundary events and
connectors then treat them like the other piece boundaries.
Source: 10-terminal.tex:9–19,350–360,1135–1145. -/
structure TerminalPieceSplit {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (ε : ℝ) where
  count : ℕ
  piece : Fin count → ScalarIdentityPiece A
  subset : ∀ l, (piece l).region ⊆ P.region
  dense : ∀ p, {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} ⊆
    ⋃ l, closure {z : Plane | Fin.append p (planeCoordinates z) ∈ (piece l).region}
  forms : ∀ l, (∀ x ∈ (piece l).region,
      (piece l).scalar (fun i => x (Fin.castAdd 2 i)) ((piece l).coordinate x) = 0) ∨
    Nonempty (TerminalBoxForm (piece l) ε) ∨ Nonempty (AnnulusForm (piece l) ε)
  catalog : ∀ l, TerminalPieceCatalog (piece l)
