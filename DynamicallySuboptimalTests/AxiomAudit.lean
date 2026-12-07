import DynamicallySuboptimal.Abstract
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Transitive Axiom Audit

Fails the build if any theorem in `DynamicallySuboptimal.Abstract` depends on an
axiom outside `{propext, Classical.choice, Quot.sound}`.
-/

open Lean Elab Command

run_cmd do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let abstractRoots : Array Name := #[
    ``DynamicallySuboptimal.Abstract.weaklyVisible_linear,
    ``DynamicallySuboptimal.Abstract.splay_patternAvoiding_linear,
    ``DynamicallySuboptimal.Abstract.greedy_patternAvoiding_linear,
    ``DynamicallySuboptimal.Abstract.splay_search_rotations,
    ``DynamicallySuboptimal.Abstract.splay_traversal_linear,
    ``DynamicallySuboptimal.Abstract.splay_path_linear,
    ``DynamicallySuboptimal.Abstract.greedy_traversal_linear,
    ``DynamicallySuboptimal.Abstract.greedy_path_linear,
    ``DynamicallySuboptimal.Abstract.splay_split_linear,
    ``DynamicallySuboptimal.Abstract.splay_split_rotations,
    ``DynamicallySuboptimal.Abstract.greedy_split_linear,
    ``DynamicallySuboptimal.Abstract.splay_deque_linear,
    ``DynamicallySuboptimal.Abstract.splay_deque_rotations_linear,
    ``DynamicallySuboptimal.Abstract.greedy_deque_linear
  ]
  for name in abstractRoots do
    let axioms ← collectAxioms name
    let bad := axioms.filter fun ax => !allowed.contains ax
    if !bad.isEmpty then
      throwError "Unexpected axioms for {name}: {bad}"
  logInfo m!"Axiom audit passed for all {abstractRoots.size} abstract theorems."
