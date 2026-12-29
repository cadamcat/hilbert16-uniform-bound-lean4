import Hilbert16.CleanRoom.DerivativeCenter
/-!
# Admissible widths, promotions and completed segments

A width is checked before the fresh variable is inserted. For a
promotion the chosen residual is a single coordinate at that stage.
All differentiations of its logarithm here hold the other independent
inputs fixed.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

abbrev StageWidth (U : Endpoint source) := Width (U.d + 1) U.n U.m U.k

/-- Boundedness is on a genuine ordinary neighborhood. The sign of
the limiting value is numerical positivity, in addition to positivity
of the series. Source: `05-elimination.tex:51–66,405–406,475–493`. -/
def Width.Regular (U : Endpoint source) (w : StageWidth U) : Prop :=
  Stage.wellFormed U.slots U.anchors w.unit ∧
  PacketFormula.BoundedNear U.anchors.point U.b (U.history.value w.unit) ∧
  ∃ c : ℝ, 0 < c ∧ Tendsto (U.history.value w.unit ∘ U.anchors.point) atTop (𝓝 c)

def Width.current (U : Endpoint source) (w : StageWidth U) := U.history.value w.formula

/-- The residual in the coordinates before consuming the last
ordinary input. Source: `05-elimination.tex:103–118`. -/
def Promotion.directSlot {d s f : ℕ} (p : Promotion d s f) : Fin ((d + 1) + f) :=
  match p.residual with
  | .bounded j => Fin.castAdd f j.castSucc
  | .free j => Fin.natAdd (d + 1) j

/-- A row has no dependence on the bounded residual if its partial
vanishes on a neighborhood of the ordinary limit along the free
inputs. The derivative is taken with all other inputs fixed.
In `ResidualChain`, `PacketCore.realBackground_analytic` gives
differentiability on the room, so the zero default of `fderiv`
at a nondifferentiable point cannot certify independence.
Source: `02-flags.tex:159–188`, `05-elimination.tex:103–117,138–155`. -/
def noBackgroundEdge {N : ℕ} (a : ℕ → Space N) (room : Set (Space N))
    (ξ : Fin N) (g : Space N → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ t in atTop, ∀ x ∈ room, dist x (a t) < r →
    fderiv ℝ g x (Pi.single ξ 1) = 0

/-- Only the last conversion can reach the residual, through a
coefficient for a free residual or through the current background
for a bounded one. The background derivative is taken in the
independent coordinates of insertion. A prior transverse solve can
introduce dependence through its root in a subsequent replay.
Source: `02-flags.tex:159–188`, `05-elimination.tex:138–155,254–262,
295–332,354–372`. -/
def soleChain {l length N : ℕ} (F : FlagSignature m k) (p : Promotion l m k)
    (node : Fin length ↪o Fin m) (a : ℕ → Space N) (room : Set (Space N))
    (ξ : Fin N) (background : Fin m → Space N → ℝ) (atInsertion : Prop) : Prop :=
  (∀ j, p.exponent (node j) ≠ 0 → j.val = 0) ∧
  (∀ i, Factors.used F p.exponent i → ∀ j, F.coefficient i (node j) ≠ 0 →
    ∃ prior, i = node prior ∧ prior.val + 1 = j.val) ∧
  (∀ j, p.residual = .free j →
    (p.exponent (F.freeNode j) ≠ 0 → length = 0) ∧
    ∀ i, Factors.used F p.exponent i → F.coefficient i (F.freeNode j) ≠ 0 →
      ∃ last, i = node last ∧ last.val + 1 = length) ∧
  (∀ j, p.residual = .bounded j → 0 < length → p.remainder j.castSucc = 0) ∧
  (atInsertion →
    ∀ j, p.residual = .bounded j → ∀ i, Factors.used F p.exponent i →
      ¬ noBackgroundEdge a room ξ (background i) →
        ∃ last, i = node last ∧ last.val + 1 = length)

/-- The residual is direct or lies at the end of one chain of new
dependent nodes. Each conversion contributes the scale of that
node and a sign. A bounded residual need only occur at the last
conversion. A relative Taylor correction retains the limiting
logarithmic derivative ratio.
Source: `02-flags.tex:159–188`, `05-elimination.tex:138–155,295–314`. -/
def ResidualChain {l : ℕ} (p : Promotion l I.m I.k) (ret : Retention X I)
    (U : Endpoint source) (w : StageWidth U) (ξ : Fin (U.n + U.k))
    (atInsertion : Prop) : Prop :=
  ∃ (same : I.m = U.m) (length : ℕ) (node : Fin length ↪o Fin I.m),
    soleChain I.F p node U.anchors.point U.field.core.realDomain ξ
      (fun i x => U.field.core.realBackgroundFunction x (Fin.cast same i)) atInsertion ∧
    (∀ i, node i ∉ range ret.node ∧ node i ∉ range I.F.freeNode) ∧
    (∀ i : Fin length, i.val = 0 → |p.exponent (node i)| = 1) ∧
    (∀ i j : Fin length, j.val = i.val + 1 → |I.F.coefficient (node i) (node j)| = 1) ∧
    (∀ j, p.residual = .bounded j → length = 0 → |p.remainder j.castSucc| = 1) ∧
    (∀ j, p.residual = .free j →
      j ∉ range ret.free ∧ (length = 0 → |p.exponent (I.F.freeNode j)| = 1) ∧
      ∀ i : Fin length, i.val + 1 = length → |I.F.coefficient (node i) (I.F.freeNode j)| = 1) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, ∀ i,
      U.field.scale (U.anchors.point a) (Fin.cast same (node i)) ≤
        K * (1 + |Real.log (w.current U (U.anchors.point a))|)) ∧
    Tendsto (fun a =>
      let x := U.anchors.point a
      |fderiv ℝ (Real.log ∘ w.current U) x (Pi.single ξ 1)| /
        ∏ i, U.field.scale x (Fin.cast same (node i))) atTop (𝓝 1)

/-- Direct logarithmic derivative, including the upper bound along
the single residual chain, and the small physical feedback.
Source: `05-elimination.tex:100–135,138–175`. -/
def LogSensitivity (U : Endpoint source) (w : StageWidth U)
    (ξ z : Fin (U.n + U.k)) (margin : ℝ) : Prop :=
  let L := Real.log ∘ w.current U
  let direct := fun x => fderiv ℝ L x (Pi.single ξ 1)
  let feedback := fun x => w.current U x * fderiv ℝ L x (Pi.single z 1)
  Tendsto (feedback ∘ U.anchors.point) atTop (𝓝 0) ∧
  ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ᶠ a in atTop,
    let x := U.anchors.point a
    margin ≤ |direct x| ∧ |direct x| ≤ K * (1 + |L x|) ^ N

/-- Only divisors in the unit of the prescribed expression are
tested here. Account for the exterior monomial and its triangular
derivative factors in the lift itself.
Source: `05-elimination.tex:69–82,233–239,283–294,419–423,970–982`. -/
def PacketFormula.moderateDivisors {d : ℕ} (f : PacketFormula d n m k)
    (ps : List Instruction) (scale : ℕ → Space m) (width : ℕ → ℝ) : Prop :=
  ∀ δ ∈ (f.exposed ps).exponents, exponentOfCoordinates m δ < 0 →
    Factors.moderate (-δ) scale width

/-- Use the prescribed width on its initial chart and clock, before
choosing a member of the family or a Taylor depth.
Source: `05-elimination.tex:69–82,233–241,403–423,452–461`. -/
def Width.moderateUnit (I : Endpoint source) (w : StageWidth I) : Prop :=
  w.unit.moderateDivisors I.instructions (I.field.scale ∘ I.anchors.point)
    (w.current I ∘ I.anchors.point)

end Hilbert16.CleanRoom
