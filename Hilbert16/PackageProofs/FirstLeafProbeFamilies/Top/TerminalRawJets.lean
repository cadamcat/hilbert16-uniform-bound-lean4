import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.IndependentJets
import Hilbert16.PackageProofs.TerminalIsolation.OrdinaryProjection
import Hilbert16.PackageProofs.TerminalIsolation.TerminalRawJets
import Hilbert16.Retest.FormalArray
/-!
# Terminal coefficient jets on an arbitrary actual test

The leaf label identifies the actual raw representative with the ordinary
coefficient on its common room, for every independent derivative.
Source: 03-separation.tex:1065–1166,1226–1238,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private def probeTerminalRawPoint {Tag : Type} {d : ℕ}
    (f : LiftedFunction Tag d) (x : ComplexSpace d) : Type :=
  PSigma fun r : f.Representative =>
    PSigma fun h : x ∈ f.domain r =>
      PSigma fun v : ℂ => v = f.value r x

private theorem probeTerminalRawPoint_rep {Tag : Type} {d : ℕ}
    {f g : LiftedFunction Tag d} (hfg : f = g) (x : ComplexSpace d)
    (r : f.Representative) (hr : x ∈ f.domain r) :
    (Eq.mp (congrArg (fun q => probeTerminalRawPoint q x) hfg)
      ⟨r, ⟨hr, ⟨f.value r x, rfl⟩⟩⟩).1 =
      Eq.mp (congrArg (fun q => q.Representative) hfg) r := by
  cases hfg
  rfl

private theorem probeTerminalRawFunction_value_transport {Tag : Type} {d : ℕ}
    {f g : LiftedFunction Tag d} (hfg : f = g) (r : f.Representative) :
    f.value r = g.value (Eq.mp (congrArg (fun q => q.Representative) hfg) r) := by
  cases hfg
  rfl

theorem probe_terminal_raw_jet {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) {p : Fin m} {ell : Space m} (sign : Bool) (c : ℝ)
    (last : p.val + 1 = m) {z : ℂ}
    (hzRoom : z ∈ (T.geometry.room sign p).domain)
    (hzRaw : z ∈ E.domain sign
      (PacketLabel.child p (prefixCoefficients ell p) c))
    (hcoeff : R.ordinary.larger ⊆
      (C.coefficient sign (Function.update ell p c)).domain)
    (word : List (ComplexDerivativeSlot (n + k))) :
    (E.raw sign
      (PacketLabel.child p (prefixCoefficients ell p) c)).jet word z =
      complexIndependentJet word
        (fun x => (C.coefficient sign (Function.update ell p c)).value
          (terminalOrdinaryProjection x)) (T.input z) := by
  have hordinary := (T.room_ordinary_range hzRoom).2
  obtain ⟨W, r, _, hzW, _, hrep⟩ :=
    (E.raw sign
      (PacketLabel.child p (prefixCoefficients ell p) c)).locally_represented z hzRaw
  obtain ⟨hin, hjets⟩ := hrep z ⟨hzW, hzRaw⟩
  have hlabel := terminalChildLabel_eq_leaf p last ell c
  have hrawEq : C.raw sign (PacketLabel.child p (prefixCoefficients ell p) c) =
      C.raw sign (PacketLabel.leaf m (Function.update ell p c)) :=
    congrArg (C.raw sign) hlabel
  let pointLeaf := Eq.mp (congrArg (fun f => probeTerminalRawPoint f (T.input z)) hrawEq)
    ⟨r, ⟨hin,
      ⟨(C.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)).value r
        (T.input z), rfl⟩⟩⟩
  let rLeaf := pointLeaf.1
  have hrawDomain : T.input z ∈
      (C.raw sign (PacketLabel.leaf m (Function.update ell p c))).domain rLeaf :=
    pointLeaf.2.1
  have hrepEq : rLeaf = Eq.mp (congrArg (fun f => f.Representative) hrawEq) r :=
    probeTerminalRawPoint_rep hrawEq (T.input z) r hin
  have hrawFunctionEq : (C.raw sign
      (PacketLabel.child p (prefixCoefficients ell p) c)).value r =
        (C.raw sign (PacketLabel.leaf m (Function.update ell p c))).value rLeaf := by
    rw [hrepEq]
    exact probeTerminalRawFunction_value_transport hrawEq r
  have hinputProj : (fun j => T.input z (Fin.castAdd k j)) =
      T.ordinary.value z := by
    funext j
    simp [PacketTest.input]
  have hcoeffDomain : terminalOrdinaryProjection (T.input z) ∈
      (C.coefficient sign (Function.update ell p c)).domain := by
    rw [terminalOrdinaryProjection_coordinates, hinputProj]
    exact hcoeff hordinary
  let U := (C.raw sign (PacketLabel.leaf m (Function.update ell p c))).domain rLeaf ∩
    terminalOrdinaryProjection ⁻¹'
      (C.coefficient sign (Function.update ell p c)).domain
  have hUopen : IsOpen U :=
    (C.raw sign (PacketLabel.leaf m (Function.update ell p c))).domain_open rLeaf |>.inter
      ((C.coefficient sign (Function.update ell p c)).domain_open.preimage
        (terminalOrdinaryProjectionRCLM n k).continuous)
  have hUmem : T.input z ∈ U := ⟨hrawDomain, hcoeffDomain⟩
  have hfg : ∀ x ∈ U,
      (C.raw sign (PacketLabel.leaf m (Function.update ell p c))).value rLeaf x =
        (C.coefficient sign (Function.update ell p c)).value
          (terminalOrdinaryProjection x) := by
    intro x hx
    have hxcoeff := hx.2
    change terminalOrdinaryProjection x ∈
      (C.coefficient sign (Function.update ell p c)).domain at hxcoeff
    rw [terminalOrdinaryProjection_coordinates x] at hxcoeff
    have hterminal := C.terminal_identity sign (Function.update ell p c) rLeaf x
      hx.1 hxcoeff
    rw [terminalOrdinaryProjection_coordinates x]
    exact hterminal
  calc
    _ = complexIndependentJet word
          ((C.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)).value r)
          (T.input z) := by
            exact hjets word
    _ = complexIndependentJet word
          ((C.raw sign (PacketLabel.leaf m (Function.update ell p c))).value rLeaf)
          (T.input z) := by rw [hrawFunctionEq]
    _ = complexIndependentJet word
          (fun x => (C.coefficient sign (Function.update ell p c)).value
            (terminalOrdinaryProjection x)) (T.input z) :=
          terminalIndependentJet_eqOn_open hUopen hfg word hUmem


end Hilbert16.PackageProofs.FirstLeafProbeFamilies
