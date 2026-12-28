import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.IndependentJets
import Hilbert16.PackageProofs.TerminalIsolation.OrdinaryProjection
import Hilbert16.Retest.FormalArray
/-!
# Terminal raw jets are the ordinary coefficient jets

Source: 03-separation.tex:1065–1116,1226–1238; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

theorem terminalChildLabel_eq_leaf {m : ℕ} (p : Fin m)
    (last : p.val + 1 = m) (ell : Space m) (a : ℝ) :
    PacketLabel.child p (prefixCoefficients ell p) a =
      PacketLabel.leaf m (Function.update ell p a) := by
  have hcoeff : Fin.snoc (prefixCoefficients ell p) a =
      fun i : Fin (p.val + 1) => Function.update ell p a (Fin.cast last i) := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · have hplast : p = Fin.cast last (Fin.last p.val) := by
        apply Fin.ext
        simp [Fin.val_cast, Fin.val_last]
      simp [hplast, Function.update_self, Fin.snoc_last]
    · intro j
      have hne : Fin.cast last (Fin.castSucc j) ≠ p := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_cast, Fin.val_castSucc] at hv
        have hl := last
        omega
      rw [Fin.snoc_castSucc, Function.update_of_ne hne]
      have hindex : (⟨j.val, lt_trans j.isLt p.isLt⟩ : Fin m) =
          Fin.cast last (Fin.castSucc j) := by
        apply Fin.ext
        simp [Fin.val_cast, Fin.val_castSucc]
      rw [← hindex]
      rfl
  unfold PacketLabel.child PacketLabel.leaf
  have hindex : (⟨p.val + 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext last
  refine Sigma.ext hindex ?_
  apply (Fin.heq_fun_iff last).2
  intro i
  simpa [Fin.cast] using congrFun hcoeff i

private def terminalRawPoint {Tag : Type} {d : ℕ}
    (f : LiftedFunction Tag d) (x : ComplexSpace d) : Type :=
  PSigma fun r : f.Representative =>
    PSigma fun h : x ∈ f.domain r =>
      PSigma fun v : ℂ => v = f.value r x

private theorem terminalRawPoint_rep {Tag : Type} {d : ℕ}
    {f g : LiftedFunction Tag d} (hfg : f = g) (x : ComplexSpace d)
    (r : f.Representative) (hr : x ∈ f.domain r) :
    (Eq.mp (congrArg (fun q => terminalRawPoint q x) hfg)
      ⟨r, ⟨hr, ⟨f.value r x, rfl⟩⟩⟩).1 =
      Eq.mp (congrArg (fun q => q.Representative) hfg) r := by
  cases hfg
  rfl

private theorem terminalRawFunction_value_transport {Tag : Type} {d : ℕ}
    {f g : LiftedFunction Tag d} (hfg : f = g) (r : f.Representative) :
    f.value r = g.value (Eq.mp (congrArg (fun q => q.Representative) hfg) r) := by
  cases hfg
  rfl

theorem terminalRawJet_eq_coefficientJet {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (sign : Bool) (c : ℝ)
    (last : p.val + 1 = m) {z : ℂ}
    (hzRoom : z ∈ (G.test.geometry.room sign p).domain)
    (hzRaw : z ∈ (G.evaluation ()).domain sign
      (PacketLabel.child p (prefixCoefficients ell p) c))
    (hcoeff : G.request.ordinary.larger ⊆
      (C.coefficient sign (Function.update ell p c)).domain)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ((G.evaluation ()).raw sign
      (PacketLabel.child p (prefixCoefficients ell p) c)).jet word z =
      complexIndependentJet word
        (fun x => (C.coefficient sign (Function.update ell p c)).value
          (terminalOrdinaryProjection x)) (G.test.input z) := by
  have hordinary := (G.test.room_ordinary_range hzRoom).2
  obtain ⟨W, r, _, hzW, _, hrep⟩ :=
    ((G.evaluation ()).raw sign
      (PacketLabel.child p (prefixCoefficients ell p) c)).locally_represented z hzRaw
  obtain ⟨hin, hjets⟩ := hrep z ⟨hzW, hzRaw⟩
  have hlabel := terminalChildLabel_eq_leaf p last ell c
  have hrawEq : C.raw sign (PacketLabel.child p (prefixCoefficients ell p) c) =
      C.raw sign (PacketLabel.leaf m (Function.update ell p c)) :=
    congrArg (C.raw sign) hlabel
  let pointLeaf := Eq.mp (congrArg (fun f => terminalRawPoint f (G.test.input z)) hrawEq)
    ⟨r, ⟨by simpa [SelectedCoupledPrefix.test] using hin,
      ⟨(C.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)).value r
        (G.test.input z), rfl⟩⟩⟩
  let rLeaf := pointLeaf.1
  have hrawDomain : G.test.input z ∈
      (C.raw sign (PacketLabel.leaf m (Function.update ell p c))).domain rLeaf :=
    pointLeaf.2.1
  have hrepEq : rLeaf = Eq.mp (congrArg (fun f => f.Representative) hrawEq) r :=
    terminalRawPoint_rep hrawEq (G.test.input z) r hin
  have hrawFunctionEq : (C.raw sign
      (PacketLabel.child p (prefixCoefficients ell p) c)).value r =
        (C.raw sign (PacketLabel.leaf m (Function.update ell p c))).value rLeaf := by
    rw [hrepEq]
    exact terminalRawFunction_value_transport hrawEq r
  have hinputProj : (fun j => G.test.input z (Fin.castAdd k j)) =
      G.test.ordinary.value z := by
    funext j
    simp [PacketTest.input]
  have hcoeffDomain : terminalOrdinaryProjection (G.test.input z) ∈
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
  have hUmem : G.test.input z ∈ U := ⟨hrawDomain, hcoeffDomain⟩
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
          (G.test.input z) := by
            simpa [SelectedCoupledPrefix.test] using hjets word
    _ = complexIndependentJet word
          ((C.raw sign (PacketLabel.leaf m (Function.update ell p c))).value rLeaf)
          (G.test.input z) := by rw [hrawFunctionEq]
    _ = complexIndependentJet word
          (fun x => (C.coefficient sign (Function.update ell p c)).value
            (terminalOrdinaryProjection x)) (G.test.input z) :=
          terminalIndependentJet_eqOn_open hUopen hfg word hUmem

end Hilbert16.PackageProofs.TerminalIsolation
