/* link stubs: verify_lean never takes the GPU path */
int rfg_gpu_available(void) { return 0; }
const char *rfg_gpu_status(void) { return "none"; }
void *rfg_gpu_job_new() { return 0; }
int rfg_gpu_job_run() { return 0; }
void rfg_gpu_job_free() {}
