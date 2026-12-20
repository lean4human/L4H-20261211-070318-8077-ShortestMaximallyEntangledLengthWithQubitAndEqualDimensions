import Target
import FrozenBridge

open MecPencil

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd
  exact exact_frozen_length hd
