import Hilbert16.Blueprint.Systems
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.TerminalModels.ConnectorKernels
import Hilbert16.TerminalModels.ConnectorLiftedGraphs
/-! # Retained endpoint and auxiliary blocks for connector systems -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.Graphs

abbrev connectorSystemDimension (d : ℕ) := connectorDimension d + (4 + connectorAuxiliary d)

def connectorSystemBaseSlot (d : ℕ) : Fin (connectorDimension d + 4) → Fin (connectorSystemDimension d) :=
  Fin.addCases (Fin.castAdd _) (fun j => Fin.natAdd _ (Fin.castAdd _ j))

def connectorSystemExtraSlot (d : ℕ) : Fin (connectorAuxiliary d) ↪ Fin (connectorSystemDimension d) where
  toFun := fun j => Fin.natAdd _ (Fin.natAdd 4 j)
  inj' := by
    intro i j h
    apply Fin.ext
    have hv : connectorDimension d + (4 + i.val) = connectorDimension d + (4 + j.val) := congrArg Fin.val h
    omega

def connectorArgumentSlot (d : ℕ) : Fin (connectorDimension d + 1) ↪ Fin (connectorAuxiliary d) where
  toFun := fun j => Fin.natAdd 1 j.castSucc
  inj' := by
    intro i j h
    apply Fin.ext
    have hv : 1 + i.val = 1 + j.val := congrArg Fin.val h
    omega

def connectorOutputSlot (d : ℕ) : Fin (connectorAuxiliary d) := Fin.natAdd 1 (Fin.last _)

@[simp] theorem connectorSystemExtraSlot_apply (d : ℕ) (j : Fin (connectorAuxiliary d)) :
    connectorSystemExtraSlot d j = Fin.natAdd (connectorDimension d) (Fin.natAdd 4 j) := rfl

@[simp] theorem connectorArgumentSlot_apply (d : ℕ) (j : Fin (connectorDimension d + 1)) :
    connectorArgumentSlot d j = Fin.natAdd 1 j.castSucc := rfl

def connectorSystemBase (d : ℕ) : Space (connectorSystemDimension d) →L[ℝ] Space (connectorDimension d + 4) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (connectorSystemBaseSlot d j)

def connectorSystemExtra (d : ℕ) : Space (connectorSystemDimension d) →L[ℝ] Space (connectorAuxiliary d) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (connectorSystemExtraSlot d j)

def connectorSystemArguments (d : ℕ) :
    Space (connectorSystemDimension d) →L[ℝ] Space (connectorDimension d + 1) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (connectorSystemExtraSlot d (connectorArgumentSlot d j))

def connectorSystemRegroup (d : ℕ) : Space (connectorSystemDimension d) →L[ℝ]
    Space ((connectorDimension d + 4) + connectorAuxiliary d) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj
    (Fin.addCases (connectorSystemBaseSlot d) (connectorSystemExtraSlot d) j)

@[simp] theorem connectorSystemBase_append (d : ℕ) (p : Space (connectorDimension d))
    (e : Space 4) (extra : Space (connectorAuxiliary d)) :
    connectorSystemBase d (Fin.append p (Fin.append e extra)) = Fin.append p e := by
  ext j
  refine Fin.addCases ?_ ?_ j <;> intro i <;> simp [connectorSystemBase, connectorSystemBaseSlot]

@[simp] theorem connectorSystemExtra_append (d : ℕ) (p : Space (connectorDimension d))
    (e : Space 4) (extra : Space (connectorAuxiliary d)) :
    connectorSystemExtra d (Fin.append p (Fin.append e extra)) = extra := by
  ext j
  simp [connectorSystemExtra]

@[simp] theorem connectorSystemArguments_append (d : ℕ) (p : Space (connectorDimension d))
    (e : Space 4) (extra : Space (connectorAuxiliary d)) :
    connectorSystemArguments d (Fin.append p (Fin.append e extra)) = fun j => extra (connectorArgumentSlot d j) := by
  ext j
  simp [connectorSystemArguments]

@[simp] theorem connectorSystemRegroup_append (d : ℕ) (p : Space (connectorDimension d))
    (e : Space 4) (extra : Space (connectorAuxiliary d)) :
    connectorSystemRegroup d (Fin.append p (Fin.append e extra)) = Fin.append (Fin.append p e) extra := by
  ext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    refine Fin.addCases ?_ ?_ i <;> intro k <;>
      simp [connectorSystemRegroup, connectorSystemBaseSlot]
  · intro i
    simp [connectorSystemRegroup]

@[simp] theorem firstBlock_connectorSystemRegroup (d : ℕ) (z : Space (connectorSystemDimension d)) :
    firstBlockCLM _ _ (connectorSystemRegroup d z) = connectorSystemBase d z := by
  ext j
  simp [firstBlockCLM, connectorSystemRegroup, connectorSystemBase]

@[simp] theorem lastBlock_connectorSystemRegroup (d : ℕ) (z : Space (connectorSystemDimension d)) :
    lastBlockCLM _ _ (connectorSystemRegroup d z) = connectorSystemExtra d z := by
  ext j
  simp [lastBlockCLM, connectorSystemRegroup, connectorSystemExtra]

theorem connectorSystemExtra_argument (d : ℕ) (z : Space (connectorSystemDimension d))
    (j : Fin (connectorDimension d + 1)) :
    connectorSystemExtra d z (connectorArgumentSlot d j) = connectorSystemArguments d z j := rfl

end Hilbert16.TerminalModels
