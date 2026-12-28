// Minimal Vulkan compute host: one queue, eight storage buffers per set, push constants.
use ash::vk;
#[derive(Clone, Copy)] pub struct Buf { pub b: vk::Buffer, pub size: u64 }
#[repr(C)] #[derive(Clone, Copy, Default)]
pub struct Pc { pub l: u32, pub mu: u32, pub off: u32, pub par: u32, pub sweep: u32, pub seed: u32, pub mode: u32, pub slot: u32,
    pub beta: f32, pub p: f32, pub c: f32, pub h: f32, pub n: u32, pub x: [u32; 3] }
pub struct Gpu { _e: ash::Entry, _i: ash::Instance, d: ash::Device, q: vk::Queue, cmd: vk::CommandBuffer, fence: vk::Fence, mem: vk::PhysicalDeviceMemoryProperties,
    layout: vk::PipelineLayout, dsl: vk::DescriptorSetLayout, pool: vk::DescriptorPool, pipes: Vec<vk::Pipeline>, st: vk::Buffer, stp: *mut u8, rec: bool, n: u32 }
pub const UPDATE: usize = 0; pub const BLOCK: usize = 1; pub const LOOPS: usize = 2;
const STAGE: u64 = 256 << 20;
impl Gpu {
    pub fn new(dir: &str, u1: bool) -> Gpu { unsafe {
        let e = ash::Entry::load().unwrap();
        let app = vk::ApplicationInfo::default().api_version(vk::API_VERSION_1_2);
        let i = e.create_instance(&vk::InstanceCreateInfo::default().application_info(&app), None).unwrap();
        let pd = i.enumerate_physical_devices().unwrap().into_iter().find(|p| i.get_physical_device_properties(*p).device_type == vk::PhysicalDeviceType::DISCRETE_GPU).expect("no gpu");
        let qf = i.get_physical_device_queue_family_properties(pd).iter().position(|f| f.queue_flags.contains(vk::QueueFlags::COMPUTE | vk::QueueFlags::GRAPHICS)).unwrap() as u32;
        let pr = [1.0f32]; let qi = [vk::DeviceQueueCreateInfo::default().queue_family_index(qf).queue_priorities(&pr)];
        let d = i.create_device(pd, &vk::DeviceCreateInfo::default().queue_create_infos(&qi), None).unwrap();
        let q = d.get_device_queue(qf, 0); let mem = i.get_physical_device_memory_properties(pd);
        let cp = d.create_command_pool(&vk::CommandPoolCreateInfo::default().queue_family_index(qf).flags(vk::CommandPoolCreateFlags::RESET_COMMAND_BUFFER), None).unwrap();
        let cmd = d.allocate_command_buffers(&vk::CommandBufferAllocateInfo::default().command_pool(cp).command_buffer_count(1)).unwrap()[0];
        let fence = d.create_fence(&vk::FenceCreateInfo::default(), None).unwrap();
        let bs: Vec<_> = (0..8).map(|b| vk::DescriptorSetLayoutBinding::default().binding(b).descriptor_type(vk::DescriptorType::STORAGE_BUFFER).descriptor_count(1).stage_flags(vk::ShaderStageFlags::COMPUTE)).collect();
        let dsl = d.create_descriptor_set_layout(&vk::DescriptorSetLayoutCreateInfo::default().bindings(&bs), None).unwrap();
        let pcr = [vk::PushConstantRange::default().stage_flags(vk::ShaderStageFlags::COMPUTE).size(std::mem::size_of::<Pc>() as u32)];
        let ls = [dsl]; let layout = d.create_pipeline_layout(&vk::PipelineLayoutCreateInfo::default().set_layouts(&ls).push_constant_ranges(&pcr), None).unwrap();
        let ps = [vk::DescriptorPoolSize::default().ty(vk::DescriptorType::STORAGE_BUFFER).descriptor_count(512)];
        let pool = d.create_descriptor_pool(&vk::DescriptorPoolCreateInfo::default().max_sets(64).pool_sizes(&ps), None).unwrap();
        let sv = (u1 as u32).to_ne_bytes(); let me = [vk::SpecializationMapEntry::default().constant_id(0).size(4)];
        let sp = vk::SpecializationInfo::default().map_entries(&me).data(&sv);
        let mut pipes = vec![];
        for f in ["update", "block", "loops"] {
            let by = std::fs::read(format!("{dir}/{f}.spv")).unwrap(); let w: Vec<u32> = by.chunks(4).map(|c| u32::from_ne_bytes(c.try_into().unwrap())).collect();
            let m = d.create_shader_module(&vk::ShaderModuleCreateInfo::default().code(&w), None).unwrap();
            let s = vk::PipelineShaderStageCreateInfo::default().stage(vk::ShaderStageFlags::COMPUTE).module(m).name(c"main").specialization_info(&sp);
            pipes.push(d.create_compute_pipelines(vk::PipelineCache::null(), &[vk::ComputePipelineCreateInfo::default().stage(s).layout(layout)], None).unwrap()[0]);
        }
        let mut g = Gpu { _e: e, _i: i, d, q, cmd, fence, mem, layout, dsl, pool, pipes, st: vk::Buffer::null(), stp: std::ptr::null_mut(), rec: false, n: 0 };
        let (b, m) = g.raw(STAGE, vk::MemoryPropertyFlags::HOST_VISIBLE | vk::MemoryPropertyFlags::HOST_COHERENT | vk::MemoryPropertyFlags::HOST_CACHED);
        g.st = b; g.stp = g.d.map_memory(m, 0, STAGE, vk::MemoryMapFlags::empty()).unwrap() as *mut u8; g } }
    unsafe fn raw(&self, size: u64, fl: vk::MemoryPropertyFlags) -> (vk::Buffer, vk::DeviceMemory) {
        let us = vk::BufferUsageFlags::STORAGE_BUFFER | vk::BufferUsageFlags::TRANSFER_SRC | vk::BufferUsageFlags::TRANSFER_DST;
        let b = self.d.create_buffer(&vk::BufferCreateInfo::default().size(size).usage(us), None).unwrap(); let r = self.d.get_buffer_memory_requirements(b);
        let t = (0..self.mem.memory_type_count).find(|&t| r.memory_type_bits >> t & 1 == 1 && self.mem.memory_types[t as usize].property_flags.contains(fl)).unwrap();
        let m = self.d.allocate_memory(&vk::MemoryAllocateInfo::default().allocation_size(r.size).memory_type_index(t), None).expect("out of GPU memory");
        self.d.bind_buffer_memory(b, m, 0).unwrap(); (b, m) }
    pub fn buf(&mut self, size: usize) -> Buf { unsafe { let size = size.max(16) as u64; let b = Buf { b: self.raw(size, vk::MemoryPropertyFlags::DEVICE_LOCAL).0, size };
        self.begin(); self.d.cmd_fill_buffer(self.cmd, b.b, 0, vk::WHOLE_SIZE, 0); self.n += 1; self.submit(); b } }
    pub fn set(&self, bs: [Buf; 8]) -> vk::DescriptorSet { unsafe {
        let ls = [self.dsl]; let s = self.d.allocate_descriptor_sets(&vk::DescriptorSetAllocateInfo::default().descriptor_pool(self.pool).set_layouts(&ls)).unwrap()[0];
        for (i, b) in bs.iter().enumerate() { let bi = [vk::DescriptorBufferInfo::default().buffer(b.b).range(vk::WHOLE_SIZE)];
            self.d.update_descriptor_sets(&[vk::WriteDescriptorSet::default().dst_set(s).dst_binding(i as u32).descriptor_type(vk::DescriptorType::STORAGE_BUFFER).buffer_info(&bi)], &[]); } s } }
    fn begin(&mut self) { if !self.rec { unsafe { self.d.begin_command_buffer(self.cmd, &vk::CommandBufferBeginInfo::default().flags(vk::CommandBufferUsageFlags::ONE_TIME_SUBMIT)).unwrap() }; self.rec = true; self.n = 0; } }
    fn barrier(&self) { unsafe { let a = vk::AccessFlags::SHADER_READ | vk::AccessFlags::SHADER_WRITE | vk::AccessFlags::TRANSFER_READ | vk::AccessFlags::TRANSFER_WRITE | vk::AccessFlags::HOST_READ;
        let m = [vk::MemoryBarrier::default().src_access_mask(vk::AccessFlags::SHADER_WRITE | vk::AccessFlags::TRANSFER_WRITE).dst_access_mask(a)];
        let s = vk::PipelineStageFlags::COMPUTE_SHADER | vk::PipelineStageFlags::TRANSFER;
        self.d.cmd_pipeline_barrier(self.cmd, s, s | vk::PipelineStageFlags::HOST, vk::DependencyFlags::empty(), &m, &[], &[]); } }
    pub fn run(&mut self, pipe: usize, set: vk::DescriptorSet, pc: &Pc, items: usize) { unsafe { self.begin();
        self.d.cmd_bind_pipeline(self.cmd, vk::PipelineBindPoint::COMPUTE, self.pipes[pipe]);
        self.d.cmd_bind_descriptor_sets(self.cmd, vk::PipelineBindPoint::COMPUTE, self.layout, 0, &[set], &[]);
        self.d.cmd_push_constants(self.cmd, self.layout, vk::ShaderStageFlags::COMPUTE, 0, std::slice::from_raw_parts(pc as *const Pc as *const u8, std::mem::size_of::<Pc>()));
        // at most 65535 groups in x: callers keep items below 4M
        let g = items.div_ceil(64) as u32; assert!(g <= 65535); self.d.cmd_dispatch(self.cmd, g, 1, 1); self.barrier(); self.n += 1; if self.n > 6000 { self.submit() } } }
    pub fn submit(&mut self) { if !self.rec { return } unsafe { self.d.end_command_buffer(self.cmd).unwrap(); let c = [self.cmd];
        self.d.queue_submit(self.q, &[vk::SubmitInfo::default().command_buffers(&c)], self.fence).unwrap();
        self.d.wait_for_fences(&[self.fence], true, 60_000_000_000).expect("gpu timeout"); self.d.reset_fences(&[self.fence]).unwrap(); self.rec = false; } }
    pub fn read<T: Copy>(&mut self, b: Buf, off: usize, n: usize) -> Vec<T> { unsafe { let sz = std::mem::size_of::<T>(); let mut v: Vec<T> = Vec::with_capacity(n); let mut done = 0;
        while done < n { let k = (n-done).min(STAGE as usize/sz); self.begin();
            self.d.cmd_copy_buffer(self.cmd, b.b, self.st, &[vk::BufferCopy { src_offset: ((off+done)*sz) as u64, dst_offset: 0, size: (k*sz) as u64 }]); self.barrier(); self.submit();
            std::ptr::copy_nonoverlapping(self.stp as *const T, v.as_mut_ptr().add(done), k); done += k; }
        v.set_len(n); v } }
    pub fn write<T: Copy>(&mut self, b: Buf, v: &[T]) { unsafe { let sz = std::mem::size_of::<T>(); let mut done = 0; self.submit();
        while done < v.len() { let k = (v.len()-done).min(STAGE as usize/sz); std::ptr::copy_nonoverlapping(v.as_ptr().add(done), self.stp as *mut T, k); self.begin();
            self.d.cmd_copy_buffer(self.cmd, self.st, b.b, &[vk::BufferCopy { src_offset: 0, dst_offset: (done*sz) as u64, size: (k*sz) as u64 }]); self.barrier(); self.submit(); done += k; } } }
}
